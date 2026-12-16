import C17.Impl.Scan

/-! # Which branch reads each lexeme

`Phase2.elementSub` reads a lexeme by its first byte, and gives it to the verified lexers when its
condition fails. `route` makes the same decisions on the file's bytes, so a profile of a file says
how many lexemes, and how many of their bytes, each branch read: the coverage map by which each
case of `Bench.Gen` is checked to hit what it is for. It is a copy of the decisions, kept in step
with `elementSub` by hand; the lexemes themselves come from the scanner. -/

namespace Bench

open FiniteStream

/-- The branches of `Phase2.spaceFast` and `Phase2.elementSub`, each `…Model` where the fast path
gives up after reading and the verified lexers read again. -/
inductive Route where
  | space | spaceModel
  | ident | identModel | number | numberModel | string | stringModel | char | charModel
  | solo | punct1 | punct2 | punctTrie
  | lineComment | lineCommentModel | blockComment | blockCommentModel | slashModel
  | dot | dotModel | lt | ltModel
  /-- Left to the verified lexers by the first byte: `?`, `\`, non-ASCII, a header name, … -/
  | modelQuestion | modelBackslash | modelNonAscii | modelHeader | modelOther
  deriving Repr, BEq, Inhabited

def Route.all : Array Route :=
  #[.space, .spaceModel, .ident, .identModel, .number, .numberModel, .string, .stringModel, .char,
    .charModel, .solo, .punct1, .punct2, .punctTrie, .lineComment, .lineCommentModel,
    .blockComment, .blockCommentModel, .slashModel, .dot, .dotModel, .lt, .ltModel,
    .modelQuestion, .modelBackslash, .modelNonAscii, .modelHeader, .modelOther]

def Route.index (r : Route) : Nat := (Route.all.findIdx? (· == r)).getD 0

def Route.name (r : Route) : String := (reprStr r).drop "Bench.Route.".length |>.toString

/-- Whether the fast path read the lexeme to the end. -/
def Route.fast : Route → Bool
  | .space | .ident | .number | .string | .char | .solo | .punct1 | .punct2 | .punctTrie
  | .lineComment | .blockComment | .dot | .lt => true
  | _ => false

section
variable (a : ByteArray)

@[inline] def byteAt (i : Nat) : UInt8 := a[i]!

/-- The first index from `i` on whose byte does not satisfy `q`. -/
def skipWhile (q : UInt8 → Bool) (i : Nat) : Nat :=
  if h : i < a.size then if q a[i] then skipWhile q (i + 1) else i else i
termination_by a.size - i

/-- `Phase2.skipBlock`: after `*/`, or `none` at a byte that is not plain or at the end. -/
def skipBlock (star : Bool) (i : Nat) : Option Nat :=
  if h : i < a.size then
    let b := a[i]
    if Plain.isPlain b then
      if star && b == 0x2F then some (i + 1) else skipBlock (b == 0x2A) (i + 1)
    else none
  else none
termination_by a.size - i

/-- `ok` if `j` is the end or its byte satisfies `stop`. -/
@[inline] def stopAt (j : Nat) (stop : UInt8 → Bool) (ok bad : Route) : Route :=
  if j < a.size then if stop (byteAt a j) then ok else bad else ok

/-- The branch that reads the white space at `i`. -/
def spaceRoute (i : Nat) : Route :=
  stopAt a (skipWhile a Plain.isSpace i) Plain.isPlain .space .spaceModel

/-- The branch that reads the lexeme at `i`, recognizing header names if `header`. -/
def route (header : Bool) (i : Nat) : Route :=
  let b := byteAt a i
  let next? := if i + 1 < a.size then some (byteAt a (i + 1)) else none
  if Plain.isNondigit b then
    stopAt a (skipWhile a Plain.isIdent (i + 1)) Plain.identStop .ident .identModel
  else if Plain.isDigit b then
    stopAt a (skipWhile a Plain.isNumber (i + 1)) Plain.numberStop .number .numberModel
  else if b == 0x22 then
    let d := skipWhile a Plain.isSChar (i + 1)
    if d < a.size && byteAt a d == 0x22 then .string else .stringModel
  else if b == 0x27 then
    let d := skipWhile a Plain.isCChar (i + 1)
    if d < a.size && byteAt a d == 0x27 && d != i + 1 then .char else .charModel
  else if Plain.isSolo b then .solo
  else if Plain.isPunct b then
    match next? with
    | none => .punct1
    | some c =>
      if Plain.isPlain c && !Plain.isPunctCont c then .punct1
      else if Plain.isPunct2Max b c then .punct2 else .punctTrie
  else if b == 0x2F then
    match next? with
    | some 0x2F => stopAt a (skipWhile a Plain.isLineChar (i + 2)) (· == 0x0A) .lineComment
        .lineCommentModel
    | some 0x2A => if (skipBlock a false (i + 2)).isSome then .blockComment else .blockCommentModel
    | _ => .slashModel
  else if b == 0x2E then
    stopAt a (i + 1) (fun c => Plain.isPlain c && !Plain.isDigit c && c != 0x2E) .dot .dotModel
  else if !header && b == 0x3C then
    match next? with
    | none => .lt
    | some 0x3D => .lt
    | some 0x3C => stopAt a (i + 2) (fun c => Plain.isPlain c && c != 0x3D) .lt .ltModel
    | some c =>
      if Plain.isPlain c && c != 0x3D && c != 0x3C && c != 0x3A && c != 0x25 then .lt else .ltModel
  else if b == 0x3F then .modelQuestion
  else if b == 0x5C then .modelBackslash
  else if b ≥ 0x80 then .modelNonAscii
  else if header && (b == 0x3C || b == 0x22) then .modelHeader
  else .modelOther

end

/-- Counts per route, of lexemes and of their bytes, and per kind of lexeme. -/
structure Profile where
  lexemes : Array Nat := .replicate Route.all.size 0
  bytes : Array Nat := .replicate Route.all.size 0
  kinds : Array Nat := .replicate 5 0
  undefined : Nat := 0
  deriving Inhabited

def Profile.add (pr : Profile) (r : Route) (len : Nat) : Profile :=
  { pr with
    lexemes := pr.lexemes.modify r.index (· + 1)
    bytes := pr.bytes.modify r.index (· + len) }

def kindIndex : Element.Kind → Nat
  | .blockComment => 0 | .lineComment => 1 | .partialComment => 2 | .ppToken => 3
  | .looseLiteral => 4

/-- Phase 3 over the file, as `scanPure` reads it, with each piece's route. -/
def profileLoop {s : Utf8.Source} (d : Directive) (p : Phase2 s) (pr : Profile) : Profile :=
  let a := s.bytes
  let space := Phase3.space p
  let q := space.after
  let i := (byteOffset p).toNat
  let pr := pr.add (spaceRoute a i) ((byteOffset q).toNat - i)
  let d := if space.any (· == '\n') then .start else d
  let header := d matches .include
  match Phase3.element? header q with
  | none => pr
  | some x =>
    let j := (byteOffset q).toNat
    let pr := pr.add (route a header j) ((byteOffset x.after).toNat - j)
    let pr := { pr with kinds := pr.kinds.modify (kindIndex x.kind) (· + 1)
                        undefined := pr.undefined + x.undefined.length }
    profileLoop (d.after x) x.after pr
termination_by (toList p).length
decreasing_by exact Phase3.step_shorter

def profile (bytes : ByteArray) : Except String Profile :=
  match Utf8.Source.check bytes with
  | .error (.malformed i) => .error s!"invalid UTF-8 at byte {i}"
  | .error .tooLarge => .error "too large"
  | .ok s => .ok (profileLoop .start (Phase2.start s) {})

/-- The share of lexemes (white space apart) that `r` read, in percent. -/
def Profile.percent (pr : Profile) (rs : List Route) : Nat :=
  let total := Route.all.foldl (init := 0) fun n r =>
    if r == .space || r == .spaceModel then n else n + pr.lexemes[r.index]!
  let hit := rs.foldl (fun n r => n + pr.lexemes[r.index]!) 0
  if total == 0 then 0 else hit * 100 / total

/-- What each family is for: the routes that must read at least the given share of its lexemes
(of its white-space runs, for `space`). -/
def expectations : List (String × List Route × Nat) :=
  [("fast_ident", [.ident], 95), ("fast_number", [.number], 95), ("fast_string", [.string], 95),
   ("fast_char", [.char], 95), ("fast_solo", [.solo], 99), ("fast_punct", [.punct1, .punct2], 95),
   ("fast_trie", [.punctTrie], 95), ("fast_line_comment", [.lineComment], 95),
   ("fast_block_comment", [.blockComment], 95), ("fast_space", [.space], 95),
   ("bail_ident_q", [.identModel], 45), ("bail_ident_utf8", [.identModel], 45),
   ("bail_number_sign", [.numberModel], 95), ("bail_string_escape", [.stringModel], 95),
   ("bail_comment_utf8", [.blockCommentModel], 95), ("bail_dot", [.dotModel], 40),
   ("model_trigraph", [.modelQuestion], 85), ("model_question", [.modelQuestion], 80),
   ("model_splice", [.identModel], 90), ("model_splice_chain", [.modelBackslash], 90),
   ("model_ucn", [.identModel], 90), ("model_escape", [.stringModel], 90),
   ("model_header", [.modelHeader], 30), ("model_prefix", [.identModel], 60),
   ("model_digraph", [.ltModel, .punctTrie], 40), ("edge_long_ident", [.ident], 99),
   ("edge_partial_comment", [.blockCommentModel], 99),
   ("edge_quotes", [.charModel, .stringModel, .modelBackslash], 90),
   ("edge_undefined", [.charModel, .stringModel], 99), ("edge_control", [.modelOther], 95),
   ("utf8_1", [.ident], 95), ("utf8_2", [.modelNonAscii], 95), ("utf8_3", [.modelNonAscii], 95),
   ("utf8_4", [.modelNonAscii], 95)]

end Bench
