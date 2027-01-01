module

public import C17.Impl.FiniteStream

/-! # Automata over streams

A deterministic automaton reads a stream one character at a time and keeps the last place that
accepted: `runN`. That this is the longest match (§6.4p4) is proved once, for every automaton, in
`C17.Impl.Automaton.Run`.

A step may ask for some *digits* first (`Step.past`). A word with a fixed number of them, as `\u` and
four, then needs no state for each digit: a loop of its own counts them down. -/

open FiniteStream

/-- What a character leads to. -/
public
inductive Step (σ : Type) where
  | stop
  | to (q : σ)
  /-- To `q`, once `k` digits are read (256 if `k` is 0). -/
  | past (k : UInt8) (q : σ)

public
structure Automaton (σ : Type) where
  step : σ → Char → Step σ
  digit : Char → Prop
  [digit_dec : DecidablePred digit]
  accept : σ → Bool
  /-- Whether `q` accepts and nothing can follow: the loop then stops without reading one more
  character. -/
  final : σ → Bool
  final_ok {q} : final q → accept q ∧ ∀ c, step q c = .stop

namespace Automaton

attribute [instance] digit_dec

variable {σ : Type} (m : Automaton σ)

/-- `step`, or one of the digits that are still to come. A word is read by `List.foldl`. -/
@[expose]
public
def next : Step σ → Char → Step σ
  | .stop,     _ => .stop
  | .to q,     c => m.step q c
  | .past k q, c => if m.digit c then if k = 1 then .to q else .past (k - 1) q else .stop

@[expose]
public
def accepts : Step σ → Bool
  | .to q => m.accept q
  | _     => false

/-- The words read from `r` to a state that accepts. -/
@[expose]
public
def Lang (r : Step σ) (w : List Char) : Prop := m.accepts (w.foldl m.next r)

variable {ρ : Type} [FiniteStream ρ Char]

/-- The last match so far: `t` with count `j`, or none if `j` is 0. The loops carry it as two
arguments, so that no character allocates. -/
@[inline]
def last (t : ρ) (j : Nat) : Option (ρ × Nat) := if j = 0 then none else some (t, j)

mutual

/-- The longest word at `s` from `q` but the empty one, or else `last t j`. `accept` and `final` are
asked of the state that `step` has just named, where the compiler knows the answer. (Setting `t` and
`j` only where a state that accepts is left for one that does not runs no faster.) -/
@[specialize m]
def loop (q : σ) (s : ρ) (n : Nat) (t : ρ) (j : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => last t j
  | some (c, s) =>
    match m.step q c with
    | .stop => last t j
    | .to r =>
      if m.final r then some (s, n + 1)
      else if m.accept r then loop r s (n + 1) s (n + 1)
      else loop r s (n + 1) t j
    | .past k r => digits r k s (n + 1 + ((k - 1).toNat + 1)) t j
termination_by (toList s).length
decreasing_by all_goals exact length_lt _h

/-- `loop` past `k` digits, which `n` counts already. -/
@[specialize m]
def digits (q : σ) (k : UInt8) (s : ρ) (n : Nat) (t : ρ) (j : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => last t j
  | some (c, s) =>
    if m.digit c then
      if k = 1 then if m.accept q then loop q s n s n else loop q s n t j
      else digits q (k - 1) s n t j
    else last t j
termination_by (toList s).length
decreasing_by all_goals exact length_lt _h

end

/-- The longest word at `s` from `r`, for `n` greater than 0. Here `r` comes last: if a caller
computed `n` after it, the compiler would keep `r` in memory until then. -/
@[inline]
public
def runN (s : ρ) (n : Nat) (r : Step σ) : Option (ρ × Nat) :=
  match r with
  | .stop => none
  | .to q => if m.final q then some (s, n) else m.loop q s n s (if m.accept q then n else 0)
  | .past k q => m.digits q k s (n + ((k - 1).toNat + 1)) s 0

/-- The longest word at `s` from `q` but the empty one. -/
@[expose, inline]
public
def runPlus (q : σ) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  next? s >>= fun (c, t) => m.runN t (n + 1) (m.step q c)

end Automaton
