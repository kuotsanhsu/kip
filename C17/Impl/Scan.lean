module

public import C17.Impl.Phases
public import C17.Impl.Scanner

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

public section

structure Stats where
  lines : Nat := 0
  spaces : Nat := 0
  tokens : Nat := 0
  comments : Nat := 0
  undefined : Array (Nat × Nat × Behavior) := #[]
  deriving BEq

/-- Where a line stands on the way to an `#include` directive (6.10p2, 6.10.2): at its start,
after `#`, after `# include` (so header names are recognized), or elsewhere. -/
inductive Directive where
  | start | hash | include | other

/-- The next stand after a preprocessing token. -/
@[inline]
def Directive.next : Directive → List Char → Directive
  | .start, ['#']
  | .start, ['%', ':'] => .hash
  | .hash, ['i', 'n', 'c', 'l', 'u', 'd', 'e'] => .include
  | _, _ => .other

namespace FiniteStream

variable {ρ} [FiniteStream ρ Char] {header : Bool} {p q : ρ} {n m : Nat}

/-- Where a line stands after the lexeme of `kind` and `n` characters at `p`. -/
@[inline]
def _root_.Directive.after (d : Directive) (kind : Element.Kind) (p : ρ) (n : Nat) : Directive :=
  match kind, d with
  -- only `#` and `%:`, then `include`, matter: other lengths are not read
  | .ppToken, .start => if n ≤ 2 then d.next (read p n) else .other
  | .ppToken, .hash => if n == 7 then d.next (read p n) else .other
  | .ppToken, _
  | .looseLiteral, _ => .other
  | _, d => d

/-- A lexeme of a language without the empty word is not empty. -/
theorem Lexeme.offset_pos_of_not_nil {L : List Char → Prop} {origin : ρ} (t : Lexeme L origin) (h : ¬L []) :
    0 < t.offset :=
  Nat.pos_of_ne_zero fun e => h $ show L ((toList origin).take 0) from e ▸ t.take_offset

theorem Element.offset_pos : ∀ x : Element header p, 0 < x.toPos.offset
  | .blockComment t => t.offset_pos_of_not_nil fun ⟨_, h, _⟩ => nomatch h
  | .lineComment t => t.offset_pos_of_not_nil fun ⟨_, h, _⟩ => nomatch h
  | .partialComment t => t.offset_pos_of_not_nil fun ⟨_, h, _⟩ => nomatch h
  | .looseLiteral t => t.offset_pos_of_not_nil Lexer.looseLiteral.lang_not_nil
  | .ppToken t => t.offset_pos_of_not_nil PreprocessingToken.not_nil

/-- Each step of phase 3 reads a lexeme, so it shortens the stream. -/
theorem step_shorter {x? : Option (Element header q)} {kind after} (hs : IsLexeme WhiteSpaces p q n)
    (hx : Element.Found x? kind after m) : (toList after).length < (toList p).length :=
  match q, n, hs, x?, kind, after, m, hx with
  | _, _, .mk w, _, _, _, _, .mk x => by
    have := w.length_after
    have : (toList x.after).length = _ := x.toPos.length_after
    have := x.toPos.offset_le
    have := x.offset_pos
    omega

/-- Phase 3, counted: white-space runs, preprocessing tokens and comments. The line counter moves
only to where a lexeme shows undefined behavior, and to the end. -/
@[specialize]
def scanPure [ByteOffset ρ] [Phase3 ρ] (a : ByteArray)
    (d : Directive) (lc : LineCounter) (p : ρ)
    (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) : Stats :=
  Phase3.space p fun q n _hs =>
  -- A logical new-line in the white space starts a line; spliced new-lines do not. Only white
  -- space with a new-line byte is read again (`Lexeme.any_eq`).
  let d :=
    if d matches .start then d
    else if hasNewLine a (byteOffset p) (byteOffset q) && any p (· == '\n') n then .start
    else d
  let spaces := if n == 0 then spaces else spaces + 1
  let header := d matches .include
  Phase3.element header q
    (fun _ => { lines := (lc.advance a a.usize).line, spaces, tokens, comments, undefined := ubs })
    fun kind after m _hx =>
      let tokens := if kind.isPPToken then tokens + 1 else tokens
      let comments := if kind.isPPToken then comments else comments + 1
      match kind.undefined header q m with
      | [] => scanPure a (Directive.after d kind q m) lc after spaces tokens comments ubs
      | xubs =>
        let off := byteOffset q
        let lc := lc.advance a off
        let ubs := xubs.foldl (init := ubs) fun acc b => acc.push (lc.line, off.toNat, b)
        scanPure a (Directive.after d kind q m) lc after spaces tokens comments ubs
termination_by (toList p).length
decreasing_by all_goals exact step_shorter _hs _hx

/-- Phase 3, printed: every lexeme with its physical line, byte offset, length and kind. -/
@[specialize]
def scanDump [ByteOffset ρ] [Phase3 ρ] (a : ByteArray)
    (d : Directive) (lc : LineCounter) (p : ρ) (st : Stats) : IO Stats :=
  Phase3.space p fun q n _hs =>
  let lp := lc.advance a (byteOffset p)
  let lc := lp.advance a (byteOffset q)
  let d := if lc.line != lp.line && any p (· == '\n') n then .start else d
  let st := if n == 0 then st else { st with spaces := st.spaces + 1 }
  let header := d matches .include
  Phase3.element header q (fun _ => pure { st with lines := (lc.advance a a.usize).line })
    fun kind after m _hx => do
      let off := (byteOffset q).toNat
      println! s!"{lc.line}:{off} {(byteOffset after).toNat - off} {kind.name} \
        {(String.ofList (read q m)).quote}"
      let st := if kind.isPPToken then { st with tokens := st.tokens + 1 } else { st with comments := st.comments + 1 }
      let undefined := (kind.undefined header q m).foldl (init := st.undefined) fun acc b => acc.push (lc.line, off, b)
      scanDump a (Directive.after d kind q m) lc after { st with undefined }
termination_by (toList p).length
decreasing_by exact step_shorter _hs _hx

end FiniteStream

/-- The behaviors' names as `repr` prints them, computed at the first report: `repr` goes through
the pretty-printer at every call, which made most of the cost of a long report. `ofNat` sends every
index past the last constructor to the last one. -/
def Behavior.names : Thunk (Array String) := .mk fun _ =>
  (List.range ((Behavior.ofNat 0x1001).ctorIdx + 1)).toArray.map $ reprStr ∘ Behavior.ofNat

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

end
