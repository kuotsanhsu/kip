module

public import C17.Impl.FastPath

@[expose] public section

/-! # `c17scan`: translation phases 1 to 3 over source files

`c17scan [--dump] [--model] FILE...`, or `c17scan --validate-only FILE...`

Each file is read into a `ByteArray`, checked as UTF-8 (stopping at the
first byte that starts no character), and read through phases 1 to 3: trigraph sequences replaced,
lines spliced, then white space, comments and preprocessing tokens, with physical lines from 0
counted from byte offsets. Phase 3 runs the fast path of `C17.Impl.FastPath`, proved equal to the
verified lexers; `--model` runs the verified lexers alone. `--dump` prints every lexeme. -/

structure Stats where
  lines : Nat := 0
  spaces : Nat := 0
  tokens : Nat := 0
  comments : Nat := 0
  undefined : Array (Nat × Nat × Behavior) := #[]

/-- Where a line stands on the way to an `#include` directive (6.10p2, 6.10.2): at its start,
after `#`, after `# include` (so header names are recognized), or elsewhere. -/
inductive Directive where
  | start | hash | include | other

/-- The next stand after a preprocessing token. -/
def Directive.next : Directive → String → Directive
  | .start, "#"
  | .start, "%:" => .hash
  | .hash, "include" => .include
  | _, _ => .other

/-- Whether a byte of `a` from `i` up to `j` is a new-line. -/
def hasNewLine (a : ByteArray) (hs : a.size < USize.size) (i j : USize) : Bool :=
  if h : i < j ∧ i < a.usize then
    have hlt : i.toNat < a.size := (ByteArray.lt_usize_iff hs).mp h.2
    if a.uget i hlt == 10 then true
    else hasNewLine a hs (i + 1) j
  else false
termination_by j.toNat - i.toNat
decreasing_by
  exact Nat.sub_lt_of_eq_add (USize.lt_iff_toNat_lt.mp h.1) Nat.one_pos
    (USize.toNat_succ_of_lt_usize h.1)

section

variable {ρ} [FiniteStream ρ Char] {h : Bool} {origin : ρ}

@[inline]
def Directive.after (d : Directive) (x : FiniteStream.Element h origin) : Directive :=
  match x.kind, d with
  -- only `#` and `%:`, then `include`, matter: other lengths are not read
  | .ppToken, .start => if x.length ≤ 2 then d.next (String.ofList x.read) else .other
  | .ppToken, .hash => if x.length == 7 then d.next (String.ofList x.read) else .other
  | .ppToken, _
  | .looseLiteral, _ => .other
  | _, d => d

@[inline]
def Stats.add (st : Stats) (x : FiniteStream.Element h origin) (line offset : Nat) : Stats :=
  let st :=
    if x.kind.isPPToken then { st with tokens := st.tokens + 1 }
    else { st with comments := st.comments + 1 }
  x.undefined.foldl (init := st) fun st b =>
    { st with undefined := st.undefined.push (line, offset, b) }

end

namespace FiniteStream

variable {ρ} [FiniteStream ρ Char]

/-- A lexeme of a language without the empty word is not empty. -/
private theorem offset_pos_of_not_nil {L : List Char → Prop} {origin : ρ}
    (t : Lexeme L origin) (h : ¬L []) : 0 < t.offset :=
  Nat.pos_of_ne_zero fun he => h (by simpa [Lexeme.text, he] using t.take_offset)

/-- Each step reads a lexeme, so it shortens the stream. -/
private theorem step_shorter [Phase3 ρ] {p : ρ} {hdr : Bool}
    {x : Element hdr (Phase3.space p).after} :
    (toList x.after).length < (toList p).length :=
  have h1 : (toList (Phase3.space p).after).length ≤ (toList p).length :=
    Eq.subst (motive := fun l => l.length ≤ (toList p).length) (Phase3.space p).drop_offset
      (Nat.le_trans (Nat.le_of_eq List.length_drop) (Nat.sub_le ..))
  have hpos : 0 < x.toPos.offset := match x with
    | .blockComment t => offset_pos_of_not_nil t fun ⟨_, h, _⟩ => nomatch h
    | .lineComment t => offset_pos_of_not_nil t fun ⟨_, h, _⟩ => nomatch h
    | .partialComment t => offset_pos_of_not_nil t fun ⟨_, h, _⟩ => nomatch h
    | .looseLiteral t => offset_pos_of_not_nil t (Lexer.looseLiteral.not_nil rfl)
    | .ppToken t => offset_pos_of_not_nil t PreprocessingToken.not_nil
  have h2 : (toList x.after).length < (toList (Phase3.space p).after).length :=
    Eq.subst (motive := fun l => l.length < _) x.toPos.drop_offset
      (Nat.lt_of_le_of_lt (Nat.le_of_eq List.length_drop)
        (Nat.sub_lt (Nat.lt_of_lt_of_le hpos x.toPos.offset_le) hpos))
  Nat.lt_of_lt_of_le h2 h1

/-- Phase 3, counted: white-space runs, preprocessing tokens and comments. The line counter moves
only to where a lexeme shows undefined behavior, and to the end. -/
@[specialize] def scanPure [ByteOffset ρ] [Phase3 ρ] (a : ByteArray) (hs : a.size < USize.size)
    (d : Directive) (lc : LineCounter) (p : ρ)
    (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) : Stats :=
  let space := Phase3.space p
  let q := space.after
  -- A logical new-line in the white space starts a line; spliced new-lines do not. Only white
  -- space with a new-line byte is read again (`Lexeme.any_eq`).
  let d :=
    if d matches .start then d
    else if hasNewLine a hs (byteOffset p) (byteOffset q) && space.any (· == '\n') then .start
    else d
  let spaces := if space.offset == 0 then spaces else spaces + 1
  match Phase3.element? (d matches .include) q with
  | none => { lines := (lc.advance a a.usize).line, spaces, tokens, comments, undefined := ubs }
  | some x =>
    let tokens := if x.kind.isPPToken then tokens + 1 else tokens
    let comments := if x.kind.isPPToken then comments else comments + 1
    let xubs := x.undefined
    if xubs.isEmpty then
      scanPure a hs (d.after x) lc x.after spaces tokens comments ubs
    else
      let off := byteOffset q
      let lc' := lc.advance a off
      let ubs := xubs.foldl (init := ubs) fun acc b => acc.push (lc'.line, off.toNat, b)
      scanPure a hs (d.after x) lc' x.after spaces tokens comments ubs
termination_by (toList p).length
decreasing_by all_goals exact step_shorter

/-- Phase 3, printed: every lexeme with its physical line, byte offset, length and kind. -/
def scanDump [ByteOffset ρ] [Phase3 ρ] (a : ByteArray) (hs : a.size < USize.size)
    (d : Directive) (lc : LineCounter) (p : ρ) (st : Stats) : IO Stats := do
  let space := Phase3.space p
  let q := space.after
  let lp := lc.advance a (byteOffset p)
  let lc' := lp.advance a (byteOffset q)
  let d := if lc'.line != lp.line && space.any (· == '\n') then .start else d
  let st := if space.offset == 0 then st else { st with spaces := st.spaces + 1 }
  match Phase3.element? (d matches .include) q with
  | none => pure { st with lines := (lc'.advance a a.usize).line }
  | some x =>
    let off := (byteOffset q).toNat
    println! s!"{lc'.line}:{off} {(byteOffset x.after).toNat - off} {x.kind.name} \
      {repr (String.ofList x.read)}"
    scanDump a hs (d.after x) lc' x.after (st.add x lc'.line off)
termination_by (toList p).length
decreasing_by all_goals exact step_shorter

end FiniteStream

def report (path : String) (bytes : Nat) (ms : Nat) (st : Stats) : IO Unit := do
  println! "{path}: {bytes} bytes, {st.lines} lines, {st.tokens} preprocessing tokens, \
    {st.comments} comments, {st.spaces} white-space runs, {ms} ms"
  for (line, offset, b) in st.undefined do
    println! "  {line}:{offset}: {repr b} ({b.ref})"

/-- **UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: a nonempty file must end in a new-line that
no backslash (or `??/`) precedes. -/
def endsBadly (a : ByteArray) : Bool :=
  let n := a.size
  n > 0 && (
    a[n - 1]! != 10 ||
    (n ≥ 2 && a[n - 2]! == 92) ||
    (n ≥ 4 && a[n - 4]! == 63 && a[n - 3]! == 63 && a[n - 2]! == 47)
  )

/-- Phase 3 over phases 1 and 2: the fast path, or with `model` the verified lexers alone. -/
def FiniteStream.scanPhase2 (s : Utf8.Source) (dump model : Bool) (st : Stats) : IO Stats :=
  if dump then
    if model then @scanDump _ _ _ Phase2.model s.bytes s.small .start {} (Phase2.start s) st
    else scanDump s.bytes s.small .start {} (Phase2.start s) st
  else
    if model then
      pure (@scanPure _ _ _ Phase2.model s.bytes s.small .start {} (Phase2.start s)
        st.spaces st.tokens st.comments st.undefined)
    else
      pure (scanPure s.bytes s.small .start {} (Phase2.start s)
        st.spaces st.tokens st.comments st.undefined)

def main (args : List String) : IO UInt32 := try
  let unknown := args.filter fun s =>
    s.startsWith "--" && s != "--dump" && s != "--model" && s != "--validate-only"
  if let flag :: _ := unknown then
    throw (IO.userError s!"c17scan: unknown option: {flag}\n\
      usage: c17scan [--dump] [--model] [--validate-only] FILE...")
  if args.contains "--validate-only" then
    for path in args.filter fun s => !s.startsWith "--" do
      let a ← IO.FS.readBinFile path
      let t₀ ← IO.monoNanosNow
      let err? := Utf8.firstError? a
      let t₁ ← IO.monoNanosNow
      let coreOk := a.validateUTF8
      let t₂ ← IO.monoNanosNow
      let mbps (ns : Nat) : Nat := if ns == 0 then 0 else a.size * 1000 / ns
      let nsOurs := t₁ - t₀
      let nsCore := t₂ - t₁
      println! "{path}: {a.size} bytes; ours {err?.isNone} \
        ({nsOurs / 1000000}.{(nsOurs / 10000) % 100} ms, {mbps nsOurs} MB/s), core {coreOk} \
        ({nsCore / 1000000}.{(nsCore / 10000) % 100} ms, {mbps nsCore} MB/s)"
  else
    for path in args.filter fun s => !s.startsWith "--" do
      let t₀ ← IO.monoMsNow
      let a ← IO.FS.readBinFile path
      match Utf8.Source.check a with
      | .error (.malformed i) =>
        let {line, ..} := LineCounter.advance a {} i.toUSize
        throw (IO.userError s!"{path}:{line}: invalid UTF-8 at byte {i}")
      | .error .tooLarge => throw (IO.userError s!"{path}: too large")
      | .ok s =>
        let st :=
          if endsBadly a then
            let t := ((LineCounter.advance a {} a.usize).line, a.size, .sourceFileEnd)
            { undefined := #[t] }
          else {}
        let st ← FiniteStream.scanPhase2 s (args.contains "--dump") (args.contains "--model") st
        let t₁ ← IO.monoMsNow
        report path a.size (t₁ - t₀) st
  return 0
catch e =>
  IO.eprintln e
  return 1
