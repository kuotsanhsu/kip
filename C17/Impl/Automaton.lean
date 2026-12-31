module

public import C17.Impl.Lexer

/-! # Longest match of an automaton

A deterministic automaton that may get stuck reads a stream one character at a time and keeps the
last place that accepted. One proof of longest match (§6.4p4) serves every such automaton, with no
condition on what starts or continues a word. What is left to prove of a lexer is that its automaton
reads the words of the standard's grammar, one character at a time (`Automaton.lang_iff`). -/

/-- A deterministic automaton that may get stuck: `step` is a Kleisli arrow of `Option`. -/
public
structure Automaton (σ γ : Type) where
  step : σ → γ → Option σ
  accept : σ → Bool
  /-- Whether nothing can follow: the loop then stops without reading one more character. -/
  final : σ → Bool
  final_ok {q} : final q → ∀ c, step q c = none

namespace Automaton

variable {σ γ : Type}

/-- The words read from `q` to a state that accepts. -/
@[expose]
public
def Lang (m : Automaton σ γ) : σ → List γ → Prop
  | q, [] => m.accept q
  | q, c :: w => ∃ r, m.step q c = some r ∧ m.Lang r w

/-- **A family of languages that steps as the automaton does is the automaton's**: say what each
state still has to read, and check the empty word and one character. -/
public
theorem lang_iff (m : Automaton σ γ) {L : σ → List γ → Prop} (nil : ∀ q, L q [] ↔ m.accept q)
    (cons : ∀ q c w, L q (c :: w) ↔ ∃ r, m.step q c = some r ∧ L r w) :
    ∀ {w q}, L q w ↔ m.Lang q w
  | [], q => nil q
  | c :: w, q => (cons q c w).trans $ exists_congr fun _ => and_congr_right fun _ =>
    m.lang_iff nil cons

/-- The state after a word. -/
@[expose]
public
def steps (m : Automaton σ γ) : σ → List γ → Option σ
  | q, [] => some q
  | q, c :: w => m.step q c >>= (m.steps · w)

public
theorem steps_append (m : Automaton σ γ) (v : List γ) :
    ∀ (u : List γ) (q : σ), m.steps q (u ++ v) = m.steps q u >>= (m.steps · v)
  | [], _ => rfl
  | c :: u, q => (congrArg (m.step q c >>= ·) $ funext $ m.steps_append v u).trans
      (Option.bind_assoc ..).symm

/-- A word, then one that leads on from where it stopped. -/
public
theorem steps_trans (m : Automaton σ γ) {q r : σ} {u v : List γ} {o : Option σ}
    (hu : m.steps q u = some r) (hv : m.steps r v = o) : m.steps q (u ++ v) = o :=
  (m.steps_append v u q).trans (hu ▸ hv)

public
theorem lang_iff_steps (m : Automaton σ γ) :
    ∀ {w q}, m.Lang q w ↔ ∃ r, m.steps q w = some r ∧ m.accept r
  | [], q => ⟨(⟨q, rfl, ·⟩), fun | ⟨_, rfl, h⟩ => h⟩
  | c :: w, q => calc m.Lang q (c :: w)
     _ ↔ ∃ r, m.step q c = some r ∧ ∃ r', m.steps r w = some r' ∧ m.accept r' :=
      exists_congr fun _ => and_congr_right fun _ => m.lang_iff_steps
     _ ↔ _ := ⟨fun ⟨r, h, r', h', a⟩ => ⟨r', Option.bind_eq_some_iff.mpr ⟨r, h, h'⟩, a⟩,
      fun ⟨r', h, a⟩ =>
        let ⟨r, h, h'⟩ := Option.bind_eq_some_iff.mp h
        ⟨r, h, r', h', a⟩⟩

/-- **What each state has read.** If `P` holds of nothing at `q₀`, and one character keeps it, then
it holds of any word at the state it leads to. -/
public
theorem invariant (m : Automaton σ γ) {P : σ → List γ → Prop}
    (step : ∀ {q u c r}, P q u → m.step q c = some r → P r (u ++ [c])) :
    ∀ {w q u r}, P q u → m.steps q w = some r → P r (u ++ w)
  | [], _, u, _, h, rfl => u.append_nil.symm ▸ h
  | c :: w, _, u, _, h, e =>
    let ⟨_, hc, hw⟩ := Option.bind_eq_some_iff.mp e
    List.append_assoc u [c] w ▸ m.invariant step (step h hc) hw

variable {ρ : Type} [FiniteStream ρ γ]
open FiniteStream

/-- The last match so far, `t` with count `k`, if there is one. -/
@[expose, inline]
public
def last (ok : Bool) (t : ρ) (k : Nat) : Option (ρ × Nat) := if ok then some (t, k) else none

/-- The longest word at `s` from `q`, or else `last ok t k`, which counts the empty word if `q`
accepts. The last match is carried as three arguments, not as an `Option`, so that no character
allocates; and `accept` and `final` are asked of the state that `step` has just named, where the
compiler knows the answer. -/
@[specialize]
public
def loop (step : σ → γ → Option σ) (accept final : σ → Bool) (q : σ) (s : ρ) (n : Nat)
    (ok : Bool) (t : ρ) (k : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => last ok t k
  | some (c, s') => match step q c with
    | none => last ok t k
    | some r =>
      if accept r then
        if final r then some (s', n + 1) else loop step accept final r s' (n + 1) true s' (n + 1)
      else loop step accept final r s' (n + 1) ok t k
termination_by (toList s).length
decreasing_by all_goals exact length_lt _h

/-- The longest word at `s` from `q`. -/
@[expose, inline]
public
def runN (m : Automaton σ γ) (q : σ) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  if m.accept q then
    if m.final q then some (s, n) else loop m.step m.accept m.final q s n true s n
  else loop m.step m.accept m.final q s n false s n

/-- `o` is the run of `L` at `s`: its longest match, and the count of what it read. -/
public
structure Run (L : List γ → Prop) (s : ρ) (n : Nat) (o : Option (ρ × Nat)) : Prop where
  munch : MaxMunch L (toList s) (o.map (toList ∘ Prod.fst))
  steps {t m} : o = some (t, m) → StepRel s n t m

variable {m : Automaton σ γ} {q : σ} {s : ρ} {n : Nat} {ok : Bool}

theorem last_eq (h : ok) : last ok s n = some (s, n) := ite_eq_left h

theorem last_eq_none (h : ¬ok) : last ok s n = none := ite_eq_right h

theorem map_last : ∀ {ok},
    (last ok s n).map (toList ∘ Prod.fst) = bif ok then some (toList s) else none
  | true | false => rfl

theorem steps_last {u l} : ∀ {ok}, last ok s n = some (u, l) → StepRel s n u l
  | true, rfl => .refl

/-- Where no character can be read, only the empty word is left. -/
theorem run_stuck (h : ∀ c w, toList s = c :: w → m.step q c = none) :
    Run (m.Lang q) s n (last (m.accept q) s n) where
  munch := map_last (s := s) (n := n) ▸ match toList s, h with
    | [], _ => .nil .rfl
    | c :: w, h => MaxMunch.empty.cons
      (fun _ => ⟨fun ⟨_, e, _⟩ => (nomatch (h c w rfl).symm.trans e), False.elim⟩) .rfl
  steps := steps_last

/-- One character, then a run from the next state. -/
theorem run_step {c r s' o} (h : next? s = some (c, s')) (hr : m.step q c = some r)
    (ho : Run (m.Lang r) s' (n + 1) o) :
    Run (m.Lang q) s n (o.or (last (m.accept q) s n)) where
  munch := (Option.map_or.trans $ congrArg _ $ map_last (s := s) (n := n)) ▸ toList_of_next? h ▸
    ho.munch.cons
    (fun _ => ⟨fun ⟨_, e, hw⟩ => Option.some.inj (hr.symm.trans e) ▸ hw, (⟨r, hr, ·⟩)⟩) .rfl
  steps := match o, ho with
    | none, _ => steps_last
    | some _, ho => fun e => (StepRel.step h n).trans (ho.steps e)

/-- From a state that does not accept, the empty word is no match. -/
theorem Run.of_or {o : Option (ρ × Nat)} (h : ¬m.accept q)
    (ho : Run (m.Lang q) s n (o.or (last (m.accept q) s n))) : Run (m.Lang q) s n o :=
  ((congrArg o.or $ last_eq_none h).trans Option.or_none) ▸ ho

theorem stuck_of_none (h : next? s = none) (c : γ) (w : List γ) (e : toList s = c :: w) :
    m.step q c = none :=
  nomatch (next?_eq_none.mp h).symm.trans e

theorem stuck_of_step {c s'} (h : next? s = some (c, s')) (hc : m.step q c = none) (d : γ)
    (w : List γ) (e : toList s = d :: w) : m.step q d = none :=
  (List.cons.inj $ (toList_of_next? h).symm.trans e).1 ▸ hc

/-- The loop finds the longest word but the empty one, `o`, or else what it was given. -/
theorem loop_eq (m : Automaton σ γ) : ∀ (q : σ) (s : ρ) (n : Nat) (ok : Bool) (t : ρ) (k : Nat),
    ∃ o : Option (ρ × Nat), loop m.step m.accept m.final q s n ok t k = o.or (last ok t k) ∧
      Run (m.Lang q) s n (o.or (last (m.accept q) s n)) :=
  loop.induct_unfolding m.step m.accept m.final
    (fun q s n ok t k x => ∃ o : Option (ρ × Nat), x = o.or (last ok t k) ∧
      Run (m.Lang q) s n (o.or (last (m.accept q) s n)))
    (fun _ _ _ _ _ _ h => ⟨none, rfl, run_stuck $ stuck_of_none h⟩)
    (fun _ _ _ _ _ _ _ _ h hc => ⟨none, rfl, run_stuck $ stuck_of_step h hc⟩)
    (fun _ _ n _ _ _ _ s' h _ hr ha hf => ⟨some (s', n + 1), rfl,
      run_step h hr $ last_eq ha ▸ run_stuck fun _ _ _ => m.final_ok hf _⟩)
    (fun _ _ n _ _ _ _ s' h _ hr ha _ ih =>
      let ⟨o, e, ho⟩ := ih
      ⟨o.or (some (s', n + 1)), e.trans (Option.or_assoc (o₂ := some _)).symm,
        run_step h hr $ last_eq ha ▸ ho⟩)
    (fun _ _ _ _ _ _ _ _ h _ hr ha ih =>
      let ⟨o, e, ho⟩ := ih
      ⟨o, e, run_step h hr $ ho.of_or ha⟩)

theorem run (m : Automaton σ γ) (q : σ) (s : ρ) (n : Nat) : Run (m.Lang q) s n (m.runN q s n) :=
  show Run _ s n (ite _ _ _) from
  if ha : m.accept q then ite_eq_left ha ▸
    if hf : m.final q then ite_eq_left hf ▸ last_eq ha ▸ run_stuck fun _ _ _ => m.final_ok hf _
    else
      let ⟨_, e, h⟩ := m.loop_eq q s n true s n
      ite_eq_right hf ▸ e ▸ show Run _ s n (Option.or _ $ some (s, n)) from last_eq ha ▸ h
  else
    let ⟨_, e, h⟩ := m.loop_eq q s n false s n
    ite_eq_right ha ▸ (e.trans Option.or_none) ▸ h.of_or ha

/-- **Longest match, once and for all.** -/
public
theorem munch_runN (m : Automaton σ γ) (q : σ) (s : ρ) (n : Nat) :
    MaxMunch (m.Lang q) (toList s) ((m.runN q s n).map (toList ∘ Prod.fst)) :=
  (m.run q s n).munch

/-- One character read by hand, then the loop: for a caller that has read the first. -/
public
theorem run_next (m : Automaton σ γ) {q : σ} (hq : m.accept q = false) (s : ρ) (n : Nat) :
    Run (m.Lang q) s n (next? s >>= fun (c, t) => m.step q c >>= fun r => m.runN r t (n + 1)) :=
  have hq : ¬m.accept q := hq ▸ Bool.false_ne_true
  have stuck h : Run (m.Lang q) s n none := last_eq_none hq ▸ run_stuck (m := m) (n := n) h
  match h : next? s with
  | none => stuck $ stuck_of_none h
  | some (c, t) =>
    show Run _ s n (m.step q c >>= _) from
    match hr : m.step q c with
    | none => stuck $ stuck_of_step h hr
    | some r => (run_step h hr $ m.run r t (n + 1)).of_or hq

/-- **An automaton is a lexer** for the words it reads from `q`, if the empty word is not one. What
starts and continues a word is left open: nothing here depends on it. -/
@[expose, inline]
public
def lexer (m : Automaton σ Char) (q : σ) (hq : m.accept q = false) : Lexer (m.Lang q) where
  runN s n := next? s >>= fun (c, t) => m.step q c >>= fun r => m.runN r t (n + 1)
  munch s n := (m.run_next hq s n).munch
  steps s n _ _ := (m.run_next hq s n).steps
  nullable := false
  first := CharSet.univ
  follow := CharSet.univ
  nullable_ok h := hq.symm.trans h
  first_ok _ := CharSet.mem_univ _
  follow_ok _ _ _ _ _ := CharSet.mem_univ _

end Automaton
