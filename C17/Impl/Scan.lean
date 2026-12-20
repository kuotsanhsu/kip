import C17.Impl.FastPath

/-! # Phase 3 over a file, counted or printed

The loops that `c17scan` runs over the stream of phases 1 and 2: white space, then a comment or
preprocessing token, until the end, recognizing header names after `#include` (6.10.2). They are
here rather than in `Main` so that the command line and the benchmarks share one compiled copy, and
a change to either does not compile them again.

**Panic and allocation discipline** (see `design.md`): `scanPure`, `hasNewLine`, `endsBadly`, and
`Behavior.name` are total and panic-free. Unavoidable Lean 4 heap allocations remain at the
runtime boundary: `Stats.undefined` grows on undefined behavior (`Array.push` and `(Nat × Nat ×
Behavior)` tuples), `Directive.after` materializes `String.ofList x.read` only for tokens of
length ≤ 2 at line start or length 7 after `#`, `Stats`/`Lexeme`/`Option` wrappers allocate when
not unboxed by the compiler, and `scanDump` allocates formatted strings for standard output. -/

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
theorem Lexeme.offset_pos_of_not_nil {L : List Char → Prop} {origin : ρ}
    (t : Lexeme L origin) (h : ¬L []) : 0 < t.offset :=
  Nat.pos_of_ne_zero fun he => h (by simpa [Lexeme.text, he] using t.take_offset)

/-- Each step reads a lexeme, so it shortens the stream: any element after any white-space lexeme
`w` at `p`. -/
theorem Element.shorter {p : ρ} {hdr : Bool} (w : Lexeme WhiteSpaces p) (x : Element hdr w.after) :
    (toList x.after).length < (toList p).length :=
  have h1 : (toList w.after).length ≤ (toList p).length :=
    Eq.subst (motive := fun l => l.length ≤ (toList p).length) w.drop_offset
      (Nat.le_trans (Nat.le_of_eq List.length_drop) (Nat.sub_le ..))
  have hpos : 0 < x.toPos.offset := match x with
    | .blockComment t => Lexeme.offset_pos_of_not_nil t fun ⟨_, h, _⟩ => nomatch h
    | .lineComment t => Lexeme.offset_pos_of_not_nil t fun ⟨_, h, _⟩ => nomatch h
    | .partialComment t => Lexeme.offset_pos_of_not_nil t fun ⟨_, h, _⟩ => nomatch h
    | .looseLiteral t => Lexeme.offset_pos_of_not_nil t (Lexer.looseLiteral.not_nil rfl)
    | .ppToken t => Lexeme.offset_pos_of_not_nil t PreprocessingToken.not_nil
  have h2 : (toList x.after).length < (toList w.after).length :=
    Eq.subst (motive := fun l => l.length < _) x.toPos.drop_offset
      (Nat.lt_of_le_of_lt (Nat.le_of_eq List.length_drop)
        (Nat.sub_lt (Nat.lt_of_lt_of_le hpos x.toPos.offset_le) hpos))
  Nat.lt_of_lt_of_le h2 h1

/-- Each step of `Phase3` reads a lexeme, so it shortens the stream. -/
theorem Phase3.step_shorter [Phase3 ρ] {p : ρ} {hdr : Bool}
    {x : Element hdr (Phase3.space p).after} :
    (toList x.after).length < (toList p).length :=
  Element.shorter _ x

/-- Phase 3, counted: white-space runs, preprocessing tokens and comments. The line counter moves
only to where a lexeme shows undefined behavior, and to the end. -/
@[specialize]
def scanPure [ByteOffset ρ] [Phase3 ρ] (a : ByteArray) (hs : a.size < USize.size)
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
decreasing_by all_goals exact Phase3.step_shorter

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
      {(String.ofList x.read).quote}"
    scanDump a hs (d.after x) lc' x.after (st.add x lc'.line off)
termination_by (toList p).length
decreasing_by all_goals exact Phase3.step_shorter

end FiniteStream

/-- The behaviors' names as `repr` prints them, computed at the first report: `repr` goes through
the pretty-printer at every call, which made most of the cost of a long report. `ofNat` sends every
index past the last constructor to the last one. -/
def Behavior.names : Thunk (Array String) := .mk fun _ =>
  (List.range ((Behavior.ofNat (Nat.succ 0x1000)).ctorIdx + 1)).toArray.map $ reprStr ∘ Behavior.ofNat

/-- `reprStr b`, from `Behavior.names`. -/
@[inline]
def Behavior.name (b : Behavior) : String :=
  Behavior.names.get.getD b.ctorIdx $ reprStr b

/-- **UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: a nonempty file must end in a new-line that
no backslash (or `??/`) precedes. -/
def endsBadly (a : ByteArray) : Bool :=
  let n := a.size
  if h1 : 0 < n then
    a[n - 1]'(by omega) != 10 ||
    (if h2 : 2 ≤ n then a[n - 2]'(by omega) == 92 else false) ||
    (if h4 : 4 ≤ n then
      a[n - 4]'(by omega) == 63 && a[n - 3]'(by omega) == 63 && a[n - 2]'(by omega) == 47
    else false)
  else false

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
