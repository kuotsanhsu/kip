module

public import C17.Impl.FiniteStream

/-! # Automata over streams

A deterministic automaton that may get stuck reads a stream one character at a time and keeps the
last place that accepted: `runN`. That this is the longest match (§6.4p4) is proved once, for every
automaton, in `C17.Impl.Automaton.Run`. -/

open FiniteStream

/-- `step` is a Kleisli arrow of `Option`, so a word is read by `List.foldlM`. -/
public
structure Automaton (σ : Type) where
  step : σ → Char → Option σ
  accept : σ → Bool
  /-- Whether `q` accepts and nothing can follow: the loop then stops without reading one more
  character. -/
  final : σ → Bool
  final_ok {q} : final q → accept q ∧ ∀ c, step q c = none

namespace Automaton

variable {σ : Type} (m : Automaton σ)

/-- The words read from `q` to a state that accepts. -/
@[expose]
public
def Lang (q : σ) (w : List Char) : Prop := (w.foldlM m.step q).any m.accept

/-- What one character keeps, a word keeps. -/
public
theorem invariant {P : σ → List Char → Prop} (h : ∀ {q u c r}, P q u → m.step q c = some r → P r (u ++ [c])) :
    ∀ {w q u r}, P q u → w.foldlM m.step q = some r → P r (u ++ w)
  | [], _, u, _, hu, rfl => u.append_nil.symm.subst hu
  | c :: w, _, u, _, hu, e =>
    let ⟨_, hc, hw⟩ := Option.bind_eq_some_iff.mp e
    u.append_cons c w |>.symm.subst $ invariant h (h hu hc) hw

variable {ρ : Type} [FiniteStream ρ Char]

/-- The longest word at `s` from `q` but the empty one, or else `t` with count `k` if `ok`: the last
match so far, carried as three arguments so that no character allocates. `accept` and `final` are
asked of the state that `step` has just named, where the compiler knows the answer. (Setting `ok`,
`t` and `k` only where a state that accepts is left for one that does not runs no faster.) -/
@[specialize]
def loop (step : σ → Char → Option σ) (accept final : σ → Bool) (q : σ) (s : ρ) (n : Nat)
    (ok : Bool) (t : ρ) (k : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => bif ok then some (t, k) else none
  | some (c, s) =>
    match step q c with
    | none => bif ok then some (t, k) else none
    | some r =>
      if final r then some (s, n + 1)
      else if accept r then loop step accept final r s (n + 1) true s (n + 1)
      else loop step accept final r s (n + 1) ok t k
termination_by (toList s).length
decreasing_by all_goals exact length_lt _h

/-- The longest word at `s` from `q`. -/
@[inline]
public
def runN (q : σ) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  if m.final q then some (s, n) else loop m.step m.accept m.final q s n (m.accept q) s n

/-- The longest word at `s` from `q` but the empty one. -/
@[expose, inline]
public
def runPlus (q : σ) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  next? s >>= fun (c, t) => m.step q c >>= (m.runN · t (n + 1))

end Automaton
