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
  /-- Whether nothing can follow: the loop then stops without reading one more character. -/
  final : σ → Bool
  final_ok {q} : final q → ∀ c, step q c = none

/-- `o` is the run of `L` at `s`: its longest match, and the count of what it read. -/
public
structure Run (L : List Char → Prop) (s : ρ) (n : Nat) (o : Option (ρ × Nat)) : Prop where
  munch : MaxMunch L (toList s) (o.map (toList ∘ Prod.fst))
  steps {t m} : o = some (t, m) → StepRel s n t m

/-- **All runs of `L` from one place are the same**, however they are computed. -/
public
theorem Run.unique : ∀ {o o'}, Run L s n o → Run L s n o' → o = o'
  | none, none, _, _ => rfl
  | none, some _, h, h' | some _, none, h', h =>
    let ⟨_, hp, e⟩ := h'.munch.sound_some
    nomatch h.munch.max_none hp e
  | some (t, m), some (u, k), h, h' =>
    have ht := h.steps rfl
    have hu := h'.steps rfl
    have : m = k :=
      let ⟨_, hp, e⟩ := h.munch.sound_some
      let ⟨_, hp', e'⟩ := h'.munch.sound_some
      have := (h.munch.max_some hp' e').length_le
      have := (h'.munch.max_some hp e).length_le
      have := congrArg List.length ht.drop_eq
      have := congrArg List.length hu.drop_eq
      have := ht.le; have := hu.le; have := ht.sub_le; have := hu.sub_le
      by simp_all; omega
    match k, this with | _, rfl => congrArg (fun t => some (t, m)) (ht.eq.symm.trans hu.eq)

namespace Automaton

theorem map_or_bif {a : Bool} : ∀ o : Option (ρ × Nat), (o <|> bif a then some (s, n) else none).map (toList ∘ Prod.fst) =
    (o.map (toList ∘ Prod.fst)).or (bif a then some (toList s) else none) :=
  match a with | true | false => fun | none | some _ => rfl

theorem steps_cond {a : Bool} {t : ρ} {k : Nat} : (bif a then some (s, n) else none) = some (t, k) → StepRel s n t k :=
  a.rec nofun fun | rfl => StepRel.refl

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
public
def loop (step : σ → Char → Option σ) (accept final : σ → Bool) (q : σ) (s : ρ) (n : Nat)
    (ok : Bool) (t : ρ) (k : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => bif ok then some (t, k) else none
  | some (c, s) =>
    match step q c with
    | none => bif ok then some (t, k) else none
    | some r =>
      if accept r then
        if final r then some (s, n + 1) else loop step accept final r s (n + 1) true s (n + 1)
      else loop step accept final r s (n + 1) ok t k
termination_by (toList s).length
decreasing_by all_goals exact length_lt _h

/-- The longest word at `s` from `q`. -/
@[expose, inline]
public
def runN (q : σ) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  if m.accept q then
    if m.final q then some (s, n) else loop m.step m.accept m.final q s n true s n
  else loop m.step m.accept m.final q s n false s n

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
      show ite _ (ite _ _ _) _ = (ite _ (ite _ _ _) _ <|> _)
      rw [loop_eq r s, loop_eq r s, loop_eq r s]
      if m.accept r then
        if m.final r then simp [*] else cases m.runPlus r s (n + 1) <;> simp [*]
      else cases m.runPlus r s (n + 1) <;> simp [*]
termination_by (toList s).length
decreasing_by all_goals exact length_lt ‹_›

theorem runN_eq (q : σ) (s : ρ) (n : Nat) :
    m.runN q s n = (m.runPlus q s n <|> bif m.accept q then some (s, n) else none) := by
  unfold runN
  split
  next ha =>
    split
    next hf => cases h : next? s <;> simp [runPlus, h, ha, m.final_ok hf]
    next => rw [loop_eq, ha]
  next ha => rw [loop_eq, Bool.not_eq_true _ |>.mp ha]

/-- **Longest match, once and for all.** -/
public
theorem run (q : σ) (s : ρ) (n : Nat) : Run (m.Lang q) s n (m.runN q s n) := by
  rw [runN_eq, runPlus]
  match h : next? s with
  | none =>
    show Run _ s n (none <|> _)
    exact {
      munch := by rw [map_or_bif, next?_eq_none.mp h]; exact .nil .rfl
      steps := steps_cond
    }
  | some (c, t) =>
    show Run _ s n ((m.step q c >>= _) <|> _)
    match hr : m.step q c with
    | none =>
      show Run _ s n (none <|> _)
      exact {
        munch := by
          rw [map_or_bif, toList_of_next? h]
          exact MaxMunch.empty.cons (fun _ => by simp [Lang, hr]) .rfl
        steps := steps_cond
      }
    | some r =>
      show Run _ s n (m.runN r t (n + 1) <|> _)
      exact {
        munch := by
          rw [map_or_bif, toList_of_next? h]
          exact (run r t (n + 1)).munch.cons (fun _ => by simp [Lang, hr]) .rfl
        steps := match m.runN r t (n + 1), run r t (n + 1) with
          | none, _ => steps_cond
          | some _, ih => (StepRel.step h n).trans ∘ ih.steps
      }
termination_by (toList s).length
decreasing_by all_goals exact length_lt h

public
theorem run_plus {q : σ} (hq : ¬m.accept q) (s : ρ) (n : Nat) : Run (m.Lang q) s n (m.runPlus q s n) := by
  have := m.run q s n
  rw [runN_eq, Bool.not_eq_true _ |>.mp hq] at this
  cases h : m.runPlus q s n <;> simpa [h] using this

end Automaton
