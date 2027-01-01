module

public import C17.Impl.Phase2
public import C17.Impl.Scanner.Undefined
public import C17.Impl.NewLines

/-! # Phase 3 over a file

`Phase3.run` pulls phase 3 over a stream to its end: white space, then a comment or preprocessing
token, again and again, recognizing header names after `#include` (6.10.2). It counts what it reads,
and gives each piece, a `Phase3.Event`, to `emit`, in whatever monad its caller runs in. So one loop
serves to print, to collect for a test and to do nothing else (`Phase3.count`), and nothing here does
IO. What `emit` is given, and what is counted, is proved in `C17.Proof.Phase3`.

It is here rather than in `Main` so that the command line and the benchmarks share one compiled
copy, and a change to either does not compile it again.

**Panic and allocation discipline** (see `design.md`): everything here is total and panic-free.
`Phase3.count` allocates nothing for a lexeme that the fast path reads; `Stats.undefined` grows on
undefined behavior (`Array.push` and `(Nat × Nat × Behavior)` tuples), and header names are read
again as lists. What else `run` allocates is what `emit` does. -/

public section

structure Stats where
  lines : Nat := 0
  spaces : Nat := 0
  tokens : Nat := 0
  comments : Nat := 0
  undefined : Array (Nat × Nat × Behavior) := #[]
  deriving BEq

/-- Where a line stands on the way to an `#include` directive (6.10p2, 6.10.2): at its start,
after `#`, after `# include` (so header names are recognized), or elsewhere. Directives are phase
4's: this belongs there once there is one. -/
inductive Directive where
  | start | hash | include | other

namespace FiniteStream

variable {ρ} [FiniteStream ρ Char] {header : Bool} {p q : ρ} {n m : Nat}

/-- Whether the first `n` characters of `s` are `w`, compared one at a time, nothing built. -/
@[specialize]
def isWord (s : ρ) : Nat → List Char → Bool
  | n + 1, d :: w =>
    match next? s with
    | some (c, t) => c == d && isWord t n w
    | none => false
  | 0, [] => true
  | _, _ => false

/-- Where a line stands after the lexeme of `kind` and `n` characters at `p`. -/
@[inline]
def _root_.Directive.after (d : Directive) (kind : Element.Kind) (p : ρ) (n : Nat) : Directive :=
  match kind, d with
  -- the length first, which settles most
  | .ppToken, .start => if n == 1 && isWord p 1 ['#'] || n == 2 && isWord p 2 ['%', ':'] then .hash else .other
  | .ppToken, .hash => if n == 7 && isWord p 7 ['i', 'n', 'c', 'l', 'u', 'd', 'e'] then .include else .other
  | .ppToken, _
  | .looseLiteral, _ => .other
  | _, d => d

/-- Where a line stands after the white space from `p` up to `q`, `n` characters: a logical new-line
in it starts a line, a spliced one does not. Only white space with a new-line byte is read again. -/
@[inline]
def _root_.Directive.afterSpace [ByteOffset ρ] (d : Directive) (a : ByteArray) (p q : ρ) (n : Nat) : Directive :=
  if d matches .start then d
  else if hasNewLine a (byteOffset p) (byteOffset q) && any p (· == '\n') n then .start
  else d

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

namespace Phase3

/-- A piece of what phase 3 reads: white space, as much as there is, a comment or a preprocessing
token. -/
structure Event (ρ : Type) where
  /-- `none` for white space. -/
  kind? : Option Element.Kind
  start : ρ
  after : ρ
  /-- In characters of phase 2. -/
  length : Nat

/-- The characters of phase 2 that the piece is made of. -/
@[inline]
def Event.text (e : Event ρ) : String := .ofList $ read e.start e.length

/-- Phase 3 from `p` to the end: each piece is given to `emit`, and white-space runs, preprocessing
tokens and comments are counted. The line counter moves only to where a lexeme shows undefined
behavior, and to the end: an `emit` that wants lines keeps a counter of its own (`withLine`). -/
@[specialize]
def run {m : Type → Type} [Monad m] [ByteOffset ρ] [Phase3 ρ] (a : ByteArray) (emit : Event ρ → m Unit)
    (d : Directive) (lc : LineCounter) (p : ρ)
    (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) : m Stats :=
  space p fun q n _hs =>
  let d := d.afterSpace a p q n
  let header := d matches .include
  let rest spaces :=
    element header q
      (fun _ => pure { lines := (lc.advance a a.usize).line, spaces, tokens, comments, undefined := ubs })
      fun kind after k _hx => emit { kind? := some kind, start := q, after, length := k } >>= fun _ =>
        let tokens := if kind.isPPToken then tokens + 1 else tokens
        let comments := if kind.isPPToken then comments else comments + 1
        match kind.undefined header q k with
        | [] => run a emit (d.after kind q k) lc after spaces tokens comments ubs
        | xubs =>
          let off := byteOffset q
          let lc := lc.advance a off
          let ubs := xubs.foldl (init := ubs) fun acc b => acc.push (lc.line, off.toNat, b)
          run a emit (d.after kind q k) lc after spaces tokens comments ubs
  if n = 0 then rest spaces
  else emit { kind? := none, start := p, after := q, length := n } >>= fun _ => rest (spaces + 1)
termination_by (toList p).length
decreasing_by all_goals exact step_shorter _hs _hx

/-- `emit`, given the physical line of each piece too: a counter moves on from piece to piece. -/
@[inline]
def withLine {m : Type → Type} [Monad m] [ByteOffset ρ] (a : ByteArray) (emit : (line : Nat) → Event ρ → m Unit)
    (e : Event ρ) : StateT LineCounter m Unit := fun lc =>
  let lc := lc.advance a (byteOffset e.start)
  emit lc.line e >>= fun _ => pure ((), lc)

/-- `run`, for the counts alone. -/
@[inline]
def count [ByteOffset ρ] [Phase3 ρ] (a : ByteArray) (d : Directive) (lc : LineCounter) (p : ρ)
    (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) : Stats :=
  Id.run $ run a (fun _ => pure ()) d lc p spaces tokens comments ubs

end Phase3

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
