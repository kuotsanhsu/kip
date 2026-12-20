import C17.Impl.Scan

/-! # Which branch reads each lexeme

`Phase2.elementSub` reads a lexeme by its first byte, and gives it to the verified lexers when its
condition fails. Each of its branches ends at a tracepoint that reports its `Phase2.Route`
(`elementSubK`, `spaceFastK`), which the program's own copy compiles away. Run here with a
tracepoint that keeps the route, the same code says how many lexemes, and how many of their bytes,
each branch read: the coverage map by which each case of `Bench.Gen` is checked to hit what it is
for. -/

namespace Bench

open FiniteStream

/-- The branches of `Phase2.spaceFast` and `Phase2.elementSub`, each `…Model` where the fast path
gives up after reading and the verified lexers read again. -/
inductive Route where
  | space | spaceModel
  | ident | identModel | number | numberModel | string | stringModel | char | charModel
  | solo | punct1 | punct2 | punctTrie | punctModel
  | lineComment | lineCommentModel | blockComment | blockCommentModel | slashModel
  | dot | dotModel | lt | ltModel
  /-- Left to the verified lexers by the first byte: `?`, `\`, non-ASCII, a header name, … -/
  | modelQuestion | modelBackslash | modelNonAscii | modelHeader | modelOther
  deriving Repr, BEq, Inhabited

def Route.all : Array Route :=
  #[.space, .spaceModel, .ident, .identModel, .number, .numberModel, .string, .stringModel, .char,
    .charModel, .solo, .punct1, .punct2, .punctTrie, .punctModel, .lineComment, .lineCommentModel,
    .blockComment, .blockCommentModel, .slashModel, .dot, .dotModel, .lt, .ltModel,
    .modelQuestion, .modelBackslash, .modelNonAscii, .modelHeader, .modelOther]

def Route.index (r : Route) : Nat := (Route.all.findIdx? (· == r)).getD 0

def Route.name (r : Route) : String := (reprStr r).drop "Bench.Route.".length |>.toString

/-- Whether the fast path read the lexeme to the end. -/
def Route.fast : Route → Bool
  | .space | .ident | .number | .string | .char | .solo | .punct1 | .punct2 | .punctTrie
  | .lineComment | .blockComment | .dot | .lt => true
  | _ => false

/-- A route of the fast path, with the verified lexers' share (`model`) split by the byte that left
the lexeme to them: `a` at `i`, header names on if `header`. -/
def Route.ofFast (a : ByteArray) (header : Bool) (i : Nat) : Phase2.Route → Route
  | .space => .space | .spaceModel => .spaceModel
  | .ident => .ident | .identModel => .identModel
  | .number => .number | .numberModel => .numberModel
  | .string => .string | .stringModel => .stringModel | .char => .char | .charModel => .charModel
  | .solo => .solo | .punct1 => .punct1 | .punct2 => .punct2 | .punctTrie => .punctTrie
  | .punctModel => .punctModel
  | .lineComment => .lineComment | .lineCommentModel => .lineCommentModel
  | .blockComment => .blockComment | .blockCommentModel => .blockCommentModel
  | .slashModel => .slashModel | .dot => .dot | .dotModel => .dotModel | .lt => .lt
  | .ltModel => .ltModel
  | .model =>
    let b := if h : i < a.size then a[i] else 0
    if b == 0x3F then .modelQuestion else if b == 0x5C then .modelBackslash
    else if b ≥ 0x80 then .modelNonAscii else if header && b == 0x3C then .modelHeader
    else .modelOther

/-- Counts per route, of lexemes and of their bytes, and per kind of lexeme. -/
structure Profile where
  lexemes : Array Nat := .replicate Route.all.size 0
  bytes : Array Nat := .replicate Route.all.size 0
  kinds : Array Nat := .replicate 5 0
  pairs : Array Nat := .replicate (Route.all.size * 5) 0
  undefined : Nat := 0
  deriving Inhabited

def Profile.getLex (pr : Profile) (r : Route) : Nat := pr.lexemes[r.index]?.getD 0
def Profile.getBytes (pr : Profile) (r : Route) : Nat := pr.bytes[r.index]?.getD 0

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
  let (r, space) := Phase2.spaceFastK p Prod.mk
  let q := space.after
  let i := (byteOffset p).toNat
  let pr := pr.add (Route.ofFast a false i r) ((byteOffset q).toNat - i)
  let d := if space.any (· == '\n') then .start else d
  let header := d matches .include
  let (r, e) := Phase2.elementSubK header q Prod.mk
  match e.val with
  | none => pr
  | some x =>
    let j := (byteOffset q).toNat
    let r' := Route.ofFast a header j r
    let k := kindIndex x.kind
    let pr := pr.add r' ((byteOffset x.after).toNat - j)
    let pr := { pr with kinds := pr.kinds.modify k (· + 1)
                        pairs := pr.pairs.modify (r'.index * 5 + k) (· + 1)
                        undefined := pr.undefined + x.undefined.length }
    profileLoop (d.after x) x.after pr
termination_by (toList p).length
decreasing_by exact Element.shorter space x

def profile (bytes : ByteArray) : Except String Profile :=
  match Utf8.Source.check bytes with
  | .error (.malformed i) => .error s!"invalid UTF-8 at byte {i}"
  | .error .tooLarge => .error "too large"
  | .ok s => .ok $ profileLoop .start (Phase2.start s) {}

/-- The share of lexemes (white space apart, unless `rs` holds only white-space routes) that `rs`
read, in percent. -/
def Profile.percent (pr : Profile) (rs : List Route) : Nat :=
  let onlySpace := !rs.isEmpty && rs.all fun r => r == .space || r == .spaceModel
  let total := Route.all.foldl (init := 0) fun n r =>
    let isSpace := r == .space || r == .spaceModel
    if isSpace == onlySpace then n + pr.getLex r else n
  let hit := rs.foldl (fun n r => n + pr.getLex r) 0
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
   ("utf8_4", [.modelNonAscii], 95),
   ("fast_slash", [.slashModel], 95), ("fast_dot", [.dot], 95), ("fast_lt", [.lt], 95),
   ("bail_space", [.spaceModel], 90), ("bail_char_escape", [.charModel], 95),
   ("bail_line_comment", [.lineCommentModel], 95),
   ("model_trigraph_splice", [.modelQuestion, .identModel], 75),
   ("model_near_miss", [.punctTrie, .dotModel, .ident, .identModel, .numberModel], 65),
   ("model_directive_edge", [.modelHeader], 8),
   ("edge_long_string", [.string], 99), ("edge_long_number", [.numberModel], 99),
   ("edge_long_splice_line", [.identModel], 95)]

end Bench
