module

public import C17.Impl.Lexer

/-! # Longest match of an automaton

A deterministic automaton that may get stuck reads a stream one character at a time and keeps the
last place that accepted. One proof of longest match (§6.4p4) serves every such automaton, with no
condition on what starts or continues a word. -/

open FiniteStream

variable {ρ : Type} [FiniteStream ρ Char] {L : List Char → Prop} {s : ρ} {n : Nat}

/-- `step` is a Kleisli arrow of `Option`, so a word is read by `List.foldlM`. -/
public
structure Automaton (σ : Type) where
  step : σ → Char → Option σ
  accept : σ → Bool
  /-- Whether `q` accepts and nothing can follow: the loop then stops without reading one more
  character. -/
  final : σ → Bool
  final_ok {q} : final q → accept q ∧ ∀ c, step q c = none

/-- `o` is the run of `L` at `s`: its longest match, and the count of what it read. -/
public
structure Run (L : List Char → Prop) (s : ρ) (n : Nat) (o : Option (ρ × Nat)) : Prop where
  munch : MaxMunch L (toList s) (o.map (toList ∘ Prod.fst))
  steps {t m} : o = some (t, m) → StepRel s n t m

/-- `o`, or else nothing read if `a`. -/
theorem Run.or_cond {a : Bool} {o : Option (ρ × Nat)}
    (h : MaxMunch L (toList s) ((o.map (toList ∘ Prod.fst)).or (bif a then some (toList s) else none)))
    (hs : ∀ {t m}, o = some (t, m) → StepRel s n t m) : Run L s n (o <|> bif a then some (s, n) else none) :=
  match o, a with
  | some _, _    => ⟨h, hs⟩
  | none,   true => ⟨h, fun | rfl => .refl⟩
  | none,   false => ⟨h, nofun⟩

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

/-- The longest word at `s` from `q` but the empty one, or else `t` with count `k` if `ok`: the last
match so far, carried as three arguments so that no character allocates. `accept` and `final` are
asked of the state that `step` has just named, where the compiler knows the answer. -/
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
