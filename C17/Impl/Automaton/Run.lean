module

public import C17.Impl.Automaton
import all C17.Impl.Automaton
public import C17.Impl.Lexeme

/-! # Longest match of an automaton

One proof of longest match (§6.4p4) serves every automaton, with no condition on what starts or
continues a word. -/

open FiniteStream

variable {ρ : Type} [FiniteStream ρ Char] {L : List Char → Prop} {s : ρ} {n : Nat}

/-- `o`, or else nothing read if `a`. -/
theorem FiniteStream.Run.or_cond {a : Bool} {o : Option (ρ × Nat)}
    (h : MaxMunch L (toList s) ((o.map (toList ∘ Prod.fst)).or (bif a then some (toList s) else none)))
    (hs : ∀ {t m}, o = some (t, m) → StepRel s n t m) : Run L s n (o <|> bif a then some (s, n) else none) :=
  match o, a with
  | some _, _    => ⟨h, hs⟩
  | none,   true => ⟨h, fun | rfl => .refl⟩
  | none,   false => ⟨h, nofun⟩

namespace Automaton

variable {σ : Type} (m : Automaton σ)

theorem loop_eq (q : σ) (s : ρ) (n : Nat) (ok : Bool) (t : ρ) (k : Nat) :
    loop m.step m.accept m.final q s n ok t k = (m.runPlus q s n <|> bif ok then some (t, k) else none) := by
  rw [loop, runPlus]
  split
  next h => rw [h]; rfl
  next c s h =>
    rw [h]
    show _ = ((m.step q c >>= _) <|> _)
    match m.step q c with
    | none => rfl
    | some r =>
      show ite _ _ (ite _ _ _) = (ite _ _ _ <|> _)
      rw [loop_eq r s, loop_eq r s, loop_eq r s]
      if m.final r then simp [*] else cases m.accept r <;> cases m.runPlus r s (n + 1) <;> simp [*]
termination_by (toList s).length
decreasing_by all_goals exact length_lt ‹_›

theorem runN_eq (q : σ) (s : ρ) (n : Nat) :
    m.runN q s n = (m.runPlus q s n <|> bif m.accept q then some (s, n) else none) :=
  if h : m.final q then
    let ⟨ha, hs⟩ := m.final_ok h
    have : m.runPlus q s n = none :=
      Option.bind_eq_none_iff.mpr fun (c, _) _ => Option.bind_eq_none_iff.mpr (hs c ▸ nofun)
    (ite_eq_left h).trans (by simp [this, ha])
  else (ite_eq_right h).trans (m.loop_eq q s n _ s n)

/-- **Longest match, once and for all.** -/
theorem run (q : σ) (s : ρ) (n : Nat) : Run (m.Lang q) s n (m.runN q s n) :=
  m.runN_eq q s n ▸
  match h : next? s with
  | none => show Run _ _ _ ((next? s >>= _) <|> _) from h ▸ .or_cond (next?_eq_none.mp h ▸ .nil .rfl) nofun
  | some (c, t) => show Run _ _ _ ((next? s >>= _) <|> _) from h ▸
    match hr : m.step q c with
    | none => show Run _ _ _ ((m.step q c >>= _) <|> _) from hr ▸
      .or_cond (toList_of_next? h ▸ MaxMunch.empty.cons (fun _ => by simp [Lang, hr]) .rfl) nofun
    | some r => show Run _ _ _ ((m.step q c >>= _) <|> _) from hr ▸
      have ih := run r t (n + 1)
      .or_cond (toList_of_next? h ▸ ih.munch.cons (fun _ => by simp [Lang, hr]) .rfl) ((StepRel.step h n).trans ∘ ih.steps)
termination_by (toList s).length
decreasing_by exact length_lt h

public
theorem run_plus {q : σ} (hq : ¬m.accept q) (s : ρ) (n : Nat) : Run (m.Lang q) s n (m.runPlus q s n) := by
  simpa [runN_eq, hq] using m.run q s n

end Automaton
