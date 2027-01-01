module

public import C17.Impl.Automaton
import all C17.Impl.Automaton
public import C17.Impl.Lexeme
import C17.Impl.Automaton.Words
import C17.Theory.MaxMunch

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

/-- The loop for `r`. -/
def loopAt (r : Step σ) (s : ρ) (n : Nat) (t : ρ) (j : Nat) : Option (ρ × Nat) :=
  match r with
  | .stop     => last t j
  | .to q     => m.loop q s n t j
  | .past k q => m.digits q k s (n + ((k - 1).toNat + 1)) t j

/-- The longest word at `s` from `r` but the empty one. -/
def runNext (r : Step σ) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  next? s >>= fun (c, t) => m.runN t (n + 1) (m.next r c)

/-- That the loop for `r` at `s` is `runNext`, whatever its last match. -/
def LoopEq (r : Step σ) (s : ρ) (n : Nat) : Prop := ∀ t j,
  m.loopAt r s n t j = (m.runNext r s n <|> last t j)

variable {m} {r : Step σ}

theorem LoopEq.runN_eq (h : m.LoopEq r s (n + 1)) :
    m.runN s (n + 1) r = (m.runNext r s (n + 1) <|> bif m.accepts r then some (s, n + 1) else none) :=
  match r with
  | .stop | .past .. => h s 0
  | .to q =>
    if hf : m.final q then
      have ⟨ha, hs⟩ := m.final_ok hf
      have : m.runNext (.to q) s (n + 1) = none :=
        Option.bind_eq_none_iff.mpr fun (c, _) _ => congrArg (m.runN _ _) (hs c)
      (ite_eq_left hf).trans (by simp [this, accepts, ha])
    else (ite_eq_right hf).trans $ (h ..).trans $ by rw [accepts]; cases m.accept q <;> rfl

/-- `runN` with a last match is the loop, with `s` for its last match if `r` accepts. -/
theorem LoopEq.or_last (h : m.LoopEq r s (n + 1)) (t : ρ) (j : Nat) :
    (m.runN s (n + 1) r <|> last t j) =
      if m.accepts r then m.loopAt r s (n + 1) s (n + 1) else m.loopAt r s (n + 1) t j := by
  rw [h.runN_eq, h, h]
  cases m.accepts r <;> cases m.runNext r s (n + 1) <;> rfl

theorem loopAt_eq (r : Step σ) (s : ρ) (n : Nat) : m.LoopEq r s n := fun t j => by
  rw [runNext]
  match r with
  | .stop => cases next? s <;> rfl
  | .to q =>
    rw [loopAt, loop]
    split
    next h => rw [h]; rfl
    next c s' h =>
      have ih r := (loopAt_eq r s' (n + 1)).or_last t j
      rw [h]
      show _ = (m.runN s' (n + 1) (m.step q c) <|> _)
      match m.step q c with
      | .stop => rfl
      | .past k r => exact (ih (.past k r)).symm
      | .to r =>
        exact if hf : m.final r then
          have e : m.runN s' (n + 1) (.to r) = some (s', n + 1) := ite_eq_left hf
          (ite_eq_left hf).trans $ congrArg (· <|> last t j) e.symm
        else (ite_eq_right hf).trans (ih (.to r)).symm
  | .past k q =>
    rw [loopAt, digits]
    split
    next h => rw [h]; rfl
    next c s' h =>
      have ih r := (loopAt_eq r s' (n + 1)).or_last t j
      rw [h]
      show _ = (m.runN s' (n + 1) (m.next (.past k q) c) <|> _)
      rw [next]
      if hd : m.digit c then
        rw [ite_eq_left hd, ite_eq_left hd]
        if hk : k = 1 then
          rw [ite_eq_left hk, ite_eq_left hk, ih, hk]
          rfl
        else
          rw [ite_eq_right hk, ite_eq_right hk, ih, toNat_pred hk, Nat.add_comm _ 1, ← Nat.add_assoc]
          rfl
      else
        rw [ite_eq_right hd, ite_eq_right hd]
        rfl
termination_by (toList s).length
decreasing_by all_goals exact length_lt ‹_›

variable (m) {n : Nat}

/-- Longest match at `s` from `r`, if past its first character. -/
theorem run_next (r : Step σ)
    (h : ∀ {c t}, next? s = some (c, t) → Run (m.Lang (m.next r c)) t (n + 1) (m.runN t (n + 1) (m.next r c))) :
    Run (m.Lang r) s n (m.runNext r s n <|> bif m.accepts r then some (s, n) else none) :=
  match hs : next? s with
  | none => show Run _ _ _ ((next? s >>= _) <|> _) from hs ▸ .or_cond (next?_eq_none.mp hs ▸ .nil .rfl) nofun
  | some _ => show Run _ _ _ ((next? s >>= _) <|> _) from hs ▸
    .or_cond (toList_of_next? hs ▸ (h hs).munch.cons (fun _ => .rfl) .rfl) ((StepRel.step hs n).trans ∘ (h hs).steps)

/-- **Longest match, once and for all.** -/
theorem run (r : Step σ) (s : ρ) (n : Nat) : Run (m.Lang r) s (n + 1) (m.runN s (n + 1) r) :=
  (loopAt_eq r s (n + 1)).runN_eq ▸ m.run_next r fun _ => run _ _ (n + 1)
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

public
theorem run_plus {q : σ} (hq : ¬m.accept q) (s : ρ) (n : Nat) : Run (m.Lang (.to q)) s n (m.runPlus q s n) :=
  have e : (m.runNext (.to q) s n <|> bif m.accepts (.to q) then some (s, n) else none) = m.runPlus q s n := by
    simp [accepts, hq]; rfl
  e ▸ m.run_next (.to q) fun _ => m.run _ _ n

end Automaton
