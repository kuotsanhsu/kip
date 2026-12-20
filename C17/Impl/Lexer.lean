module

public import C17.Theory.MaxMunch
public import C17.Impl.CharSet
public import C17.Impl.FiniteStream
public import C17.Impl.Trie

/-! # Verified lexers

A lexer for a language `L` steps past the longest prefix in `L` (§6.4p4), with a proof. Lexers are
built from combinators that check, through what can start and continue the words of each part,
that greedy matching still finds the longest prefix.

A lexer runs as `runN : ρ → Nat → Option (ρ × Nat)`: the stream after the match, and the count of
characters read, added to the count it was given. The count is an unboxed number at runtime, so
the combinators compare the lengths of two matches without building a position (`Pos`) for each;
`StepRel` says what the count means. Where a plain loop beats the combinators, `refineRunN` puts it
in their place, with the proof that it runs the same. -/

namespace FiniteStream

/-! ## Lexemes -/

section

variable {ρ γ} [FiniteStream ρ γ]

/-- The lexeme of `L` at `origin`: the longest prefix in `L`, given by the position just past it. -/
public
structure Lexeme (L : List γ → Prop) (origin : ρ) extends Pos origin where
  longest : MaxMunch L (toList origin) (some (toList after))

namespace Lexeme

variable {L : List γ → Prop} {origin : ρ}

/-- The characters of the lexeme: its spelling. -/
public
abbrev text (t : Lexeme L origin) : List γ := (toList origin).take t.offset

public
theorem take_offset (t : Lexeme L origin) : L t.text :=
  t.longest.sound_some.elim fun p ⟨hp, e⟩ =>
    have :=
      calc p ++ toList t.after
       _ = toList origin := e.symm
       _ = (toList origin).take t.offset ++ (toList origin).drop t.offset := (List.take_append_drop ..).symm
       _ = t.text ++ toList t.after := congrArg (_ ++ ·) t.drop_offset
    (congrArg L (List.append_cancel_right this)).mp hp

public
theorem le_offset (t : Lexeme L origin) {k : Nat} (hk : k ≤ (toList origin).length)
    (h : L ((toList origin).take k)) : k ≤ t.offset :=
  Nat.le_of_sub_le_sub_left hk $
    Nat.le_trans (Nat.le_of_eq (List.length_drop.symm.trans (congrArg List.length t.drop_offset)))
      (Nat.le_trans (t.longest.max_some h (List.take_append_drop ..).symm).length_le
        (Nat.le_of_eq List.length_drop))

/-- The lexeme, then what follows it: all of `origin`. -/
public
theorem text_append (t : Lexeme L origin) : t.text ++ toList t.after = toList origin :=
  Eq.subst (motive := fun l => t.text ++ l = toList origin) t.drop_offset (List.take_append_drop ..)

/-- The characters of the lexeme, read from `origin` again. -/
@[inline]
public
def read (t : Lexeme L origin) : List γ := FiniteStream.read origin t.offset
public
theorem read_eq (t : Lexeme L origin) : t.read = t.text := FiniteStream.read_eq origin t.offset

/-- Whether a character of the lexeme satisfies `f`, read from `origin` again, nothing built. -/
@[inline]
public
def any (t : Lexeme L origin) (f : γ → Bool) : Bool :=
  FiniteStream.any origin f t.offset
public
theorem any_eq (t : Lexeme L origin) (f : γ → Bool) : t.any f = t.text.any f :=
  (FiniteStream.any_eq origin f t.offset).trans (congrArg (List.any · f) (FiniteStream.read_eq ..))

/-- Lexemes are unique: `L` and `origin` determine the offset. -/
public
theorem offset_eq (t u : Lexeme L origin) : t.offset = u.offset :=
  Nat.le_antisymm (u.le_offset t.offset_le t.take_offset) (t.le_offset u.offset_le u.take_offset)

/-- **Lexemes are unique**: `L` and `origin` determine the lexeme, position and all, so any code
that finds one finds the same as any other (`Pos.ext`). -/
public
instance : Subsingleton (Lexeme L origin) where
  allEq t u := match t, u, Pos.ext (offset_eq t u) with
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

end Lexeme

/-- What a run of a lexer did, from `s` with count `n` to `t` with count `m`: it read `m - n`
characters, and `t` is `s` after them. -/
public
structure StepRel (s : ρ) (m : Nat) (t : ρ) (n : Nat) : Prop where
  le : m ≤ n
  sub_le : n - m ≤ (toList s).length
  eq : drop s (n - m) = t

namespace StepRel

variable {s t : ρ} {m n : Nat}

public
theorem drop_eq (h : StepRel s m t n) : (toList s).drop (n - m) = toList t :=
  h.eq.rec (toList_drop s (n - m)).symm

public
theorem refl : StepRel s m s m where
  le := m.le_refl
  sub_le := trans m.sub_self (Nat.zero_le _)
  eq := congrArg (drop s) m.sub_self

public
theorem step {c} (h : next? s = some (c, t)) (n : Nat) : StepRel s n t (n + 1) where
  le := n.le_succ
  sub_le := by simp [toList_of_next? h]
  eq := congrArg (drop s) (n.add_sub_cancel_left 1) |>.trans (drop_succ h)

variable {s st t : ρ} {m mn n : Nat}

public
theorem trans (hs : StepRel s m st mn) (ht : StepRel st mn t n) : StepRel s m t n :=
  let x := mn - m
  let y := n - mn
  {
    le := Nat.le_trans hs.le ht.le
    sub_le :=
      have := hs.sub_le
      have := ht.sub_le
      have :=
        calc (toList st).length
         _ = ((toList s).drop x).length := congrArg List.length hs.drop_eq.symm
         _ = (toList s).length - x := List.length_drop
      by omega
    eq :=
      calc drop s (n - m)
       _ = drop s (x + y) := congrArg (drop s) $ have := hs.le; have := ht.le; by omega
       _ = drop (drop s x) y := drop_add s x y
       _ = drop st y := congrArg (drop · y) hs.eq
       _ = t := ht.eq
  }

/-- Of two runs from the same place, the one that read more has the shorter rest. -/
public
theorem suffix_of_le (hs : StepRel st mn s m) (ht : StepRel st mn t n) (h : m ≥ n) : toList s <:+ toList t :=
  let k := m - n
  let l := toList st
  calc toList s
   _ = l.drop (m - mn) := hs.drop_eq.symm
   _ = l.drop (n - mn + k) := congrArg l.drop $ have := ht.le; by omega
   _ = (l.drop (n - mn)).drop k := l.drop_drop.symm
   _ = (toList t).drop k := congrArg (List.drop k) ht.drop_eq
   _ <:+ toList t := (toList t).drop_suffix k

end StepRel

/-- Take steps while `f` succeeds, carrying the count; each step must shorten the stream. A tail
call, so a loop. -/
@[expose, inline]
public
def iterateN (f : ρ → Nat → Option (ρ × Nat))
    (hf : ∀ s n t m, f s n = some (t, m) → (toList t).length < (toList s).length)
    (s : ρ) (n : Nat) : ρ × Nat :=
  match _h : f s n with
  | none => (s, n)
  | some (t, m) => iterateN f hf t m
termination_by (toList s).length
decreasing_by exact hf s n t m _h

/-- **A loop is its unfolding**: a function that unfolds as `iterateN f` does is `iterateN f`. This
is how a hand-written loop is shown to run as a composition of combinators. -/
theorem iterateN_unique {f : ρ → Nat → Option (ρ × Nat)} {hf} (r : ρ → Nat → ρ × Nat)
    (h : ∀ s n, (f s n).casesOn (s, n) r.uncurry = r s n) : ∀ s n, iterateN f hf s n = r s n :=
  let g s n := Option.cases (s, n) r.uncurry
  iterateN.induct_unfolding f hf (fun s n x => x = r s n)
    (fun s n e => congrArg (g s n) e.symm |>.trans (h s n))
    (fun s n s' n' e ih =>
      calc _
       _ = r s' n' := ih
       _ = g s n (f s n) := congrArg (g s n) e.symm
       _ = r s n := h s n)

end

/-! ## Words of a trie -/

namespace Trie

variable {ρ : Type} [FiniteStream ρ Char]

/-- The longest prefix of `s` in `t`, adding the characters read to `n`. Not tail recursive: meant
for short words. -/
@[specialize]
public
def runN (s : ρ) (n : Nat) (t : Trie) : Option (ρ × Nat) :=
  letI o : Option (ρ × Nat) := bif t.accept then some (s, n) else none
  match t.children with
  | [] => o
  | cs => (
    match _h : next? s with
    | none => none
    | some (c, s) => cs.lookup c >>= runN s (n + 1)
   ) <|> o
termination_by (toList s).length
decreasing_by exact length_lt _h

theorem map_or_bif {a : Bool} {s : ρ} {n : Nat} : ∀ o : Option (ρ × Nat),
    (o <|> bif a then some (s, n) else none).map (toList ∘ Prod.fst) =
      (o.map (toList ∘ Prod.fst)).or (bif a then some (toList s) else none) :=
  match a with | true | false => fun | none | some _ => rfl

public
theorem munch_runN (t : Trie) (s : ρ) (n : Nat) :
    MaxMunch (t.contains · = true) (toList s) ((runN s n t).map (toList ∘ Prod.fst)) := by
  fun_induction runN s n t with
  | case1 t s _ hcs ha => exact {
      sound _ | rfl => ⟨[], ha, rfl⟩
      max | [], _, _, e => ⟨_, rfl, [], e⟩
          | _ :: _, _, h, _ => by simp [Trie.contains, Trie.next, hcs] at h
    }
  | case2 t s _ hcs ha => exact {
      sound := nofun
      max | [], _, h, _ => nomatch h.symm.trans ha
          | _ :: _, _, h, _ => by simp [Trie.contains, Trie.next, hcs] at h
    }
  | case3 s n t body ih =>
    rw [map_or_bif]
    split
    next h =>
      rw [next?_eq_none.mp h]
      exact MaxMunch.nil .rfl
    next c s' h =>
      rw [toList_of_next? h]
      exact match hl : t.children.lookup c with
      | some t' => (ih c s' h t').cons (fun _ => by simp [Trie.contains, Trie.next, hl]) .rfl
      | none => MaxMunch.empty.cons (fun _ => by simp [Trie.contains, Trie.next, hl]) .rfl

/-- From a trie without the empty word, the run is its child's at the first character. -/
public
theorem runN_of_next? {t : Trie} (ha : t.accept = false) {s s' : ρ} {c : Char} {n : Nat}
    (h : next? s = some (c, s')) : runN s n t = t.next c >>= runN s' (n + 1) := by
  fun_cases runN s n t with
  | case1 _ ha' => nomatch ha.symm.trans ha'
  | case2 hcs _ => simp [Trie.next, hcs]
  | case3 =>
    split
    next h' => nomatch h'.symm.trans h
    next c' s'' h' =>
      cases Option.some.inj (h'.symm.trans h)
      rw [ha]
      exact Option.orElse_eq_or.trans Option.or_none

theorem steps_cond {a : Bool} {s u : ρ} {n m : Nat} :
    (bif a then some (s, n) else none) = some (u, m) → StepRel s n u m :=
  a.rec nofun fun | rfl => StepRel.refl

public
theorem steps_runN (t : Trie) (s : ρ) (n : Nat) {u m} :
    runN s n t = some (u, m) → StepRel s n u m := by
  fun_induction runN s n t with
  | case1 => exact fun | rfl => StepRel.refl
  | case2 => nofun
  | case3 s n t body ih =>
    split
    next => exact steps_cond
    next c s' h =>
      match ho : t.children.lookup c >>= runN s' (n + 1) with
      | none => exact steps_cond
      | some p =>
        intro hr
        rcases Option.bind_eq_some_iff.mp ho with ⟨t', _, hr'⟩
        cases Option.some.inj hr
        exact (StepRel.step h n).trans (ih c s' h t' hr')

end Trie

/-! ## Lexers -/

/-- A lexer for `L`: code that steps past the longest prefix in `L`, its proof, and what can start
and continue a word of `L`, to check that lexers compose without losing longest match. -/
public
structure Lexer (L : List Char → Prop) where
  /-- The stream after the longest prefix in `L`, and `n` plus the characters it holds. -/
  runN {ρ : Type} [FiniteStream ρ Char] : ρ → Nat → Option (ρ × Nat)
  munch {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    MaxMunch L (toList s) ((runN s n).map (toList ∘ Prod.fst))
  /-- The count `runN` returns is the count of characters it read. -/
  steps {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) {t m} :
    runN s n = some (t, m) → StepRel s n t m
  nullable : Bool
  first : CharSet
  follow : CharSet
  nullable_ok : L [] → nullable
  first_ok {c w} : L (c :: w) → first.Mem c
  follow_ok w c x : L w → L (w ++ c :: x) → follow.Mem c

namespace Lexer

variable {L L₁ L₂ : List Char → Prop}

/-- The stream after the longest prefix in `L`, if there is one. -/
@[inline]
public
def run (f : Lexer L) {ρ : Type} [FiniteStream ρ Char] (s : ρ) : Option ρ :=
  (f.runN s 0).map Prod.fst

public
theorem not_nil (f : Lexer L) (hn : f.nullable = false) : ¬L [] :=
  Bool.noConfusion ∘ hn.symm.trans ∘ f.nullable_ok

/-- A lexer that cannot match the empty word moves forward. -/
public
theorem shorter (f : Lexer L) (hn : f.nullable = false) {ρ} [FiniteStream ρ Char] {s t : ρ}
    {n m : Nat} (h : f.runN s n = some (t, m)) : (toList t).length < (toList s).length :=
  match f.runN s n, f.munch s n, h with
  | _, m, rfl => match m.sound_some with
    | ⟨[], hp, _⟩ => absurd hp (f.not_nil hn)
    | ⟨_ :: p, _, e⟩ => Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (List.suffix_append p _).length_le)
      (congrArg List.length e).symm

/-- One character satisfying `p`. -/
@[expose, inline]
public
def sat (p : Char → Prop) [DecidablePred p] [CharClass p] : Lexer (Single p) where
  runN s n := next? s >>= fun (c, t) => if p c then some (t, n + 1) else none
  munch {ρ} _ s _ := match next? s, toList_eq s with
    | none, e => ⟨nofun, fun | _, _, ⟨_, _, rfl⟩, e' => nomatch e.symm.trans e'⟩
    | some (c, _), e =>
      let motive (o : Option (ρ × Nat)) := MaxMunch (Single p) (toList s) $ o.map (toList ∘ Prod.fst)
      if hc : p c then (ite_eq_left hc).symm.subst (motive := motive)
        ⟨fun | _, rfl => ⟨[c], ⟨c, hc, rfl⟩, e⟩,
          fun | _, _, ⟨_, _, rfl⟩, e' => ⟨_, rfl, [], (List.cons.inj (e.symm.trans e')).2⟩⟩
      else (ite_eq_right hc).symm.subst (motive := motive)
        ⟨nofun, fun
          | _, _, ⟨_, hd, rfl⟩, e' =>
            (hc (Eq.mp (congrArg p (List.cons.inj (e.symm.trans e')).1.symm) hd)).elim⟩
  steps {_} _ _ n {_ _} h :=
    let ⟨_, hn, h⟩ := Option.bind_eq_some_iff.mp h
    let ⟨_, rfl⟩ := Option.ite_none_right_eq_some.mp h
    StepRel.step hn n
  nullable := false
  first := CharClass.ranges p
  follow := []
  nullable_ok := nofun
  first_ok {c v} h := match c, v, h with | _, [], ⟨w, hd, rfl⟩ => CharClass.mem w hd
  follow_ok := nofun

section
variable {p : Char → Prop} [DecidablePred p] [CharClass p] {ρ : Type} [FiniteStream ρ Char]
  {s t : ρ} {c : Char} {n : Nat}

/-- `sat p` reads a character of `p`. -/
public
theorem sat.runN_eq_some (h : next? s = some (c, t)) (hc : p c) : (sat p).runN s n = some (t, n + 1) :=
  Option.bind_eq_some_iff.mpr ⟨_, h, ite_eq_left hc⟩

/-- `sat p` reads nothing at a character not of `p`. -/
public
theorem sat.runN_eq_none (h : next? s = some (c, t)) (hc : ¬p c) : (sat p).runN s n = none :=
  Option.bind_eq_none_iff.mpr fun _ e => Option.some.inj (h.symm.trans e) ▸ ite_eq_right hc

end

/-- The empty word. -/
@[expose, inline]
public
def eps : Lexer (· = []) where
  runN s n := some (s, n)
  munch _ _ := {sound _ | rfl => ⟨[], rfl, rfl⟩, max | _, _, rfl, e => ⟨_, rfl, [], e⟩}
  steps _ _ _ _ | rfl => StepRel.refl
  nullable := true
  first := []
  follow := []
  nullable_ok _ := rfl
  first_ok := nofun
  follow_ok := nofun

/-- `f`, or else `g`. Longest match is kept when `f` cannot match the empty word and no
character can start both. -/
@[expose, inline]
public
def orElse (f : Lexer L₁) (g : Lexer L₂) (hn : f.nullable = false := by decide)
    (hd : f.first.Disjoint g.first := by decide) : Lexer fun w => L₁ w ∨ L₂ w where
  runN s n := f.runN s n <|> g.runN s n
  munch s n := MaxMunch.orElse (toList ∘ Prod.fst) (f.munch s n) (g.munch s n) (f.not_nil hn)
      fun _ _ _ h₁ h₂ => CharSet.Disjoint.elim hd (f.first_ok h₁) (g.first_ok h₂)
  steps _ _ s n {t m} h := match hf : f.runN s n with
    | some q => show StepRel s n t m from
      match q, show some q = some (t, m) by simpa [hf] using h with
      | _, rfl => f.steps s n hf
    | none => g.steps s n (by simpa [hf] using h)
  nullable := g.nullable
  first := f.first ++ g.first
  follow := f.follow ++ g.follow ++ cond g.nullable f.first []
  nullable_ok := Or.rec (False.rec ∘ f.not_nil hn) g.nullable_ok
  first_ok := CharSet.mem_append.mpr ∘ Or.imp f.first_ok g.first_ok
  follow_ok
    |     [], _, _, .inl h, .inr h' => nomatch f.not_nil hn h
    | _ :: _, _, _, .inl h, .inr h'
    | _ :: _, _, _, .inr h', .inl h => nomatch CharSet.Disjoint.elim hd (f.first_ok h) (g.first_ok h')
    |     [], _, _, .inr h', .inl h =>
      CharSet.mem_append.mpr $ .inr $ (g.nullable_ok h').symm.rec (f.first_ok h)
    |      w, c, x, .inl h, .inl h' =>
      CharSet.mem_append.mpr $ .inl $ CharSet.mem_append.mpr $ .inl $ f.follow_ok w c x h h'
    |      w, c, x, .inr h, .inr h' =>
      CharSet.mem_append.mpr $ .inl $ CharSet.mem_append.mpr $ .inr $ g.follow_ok w c x h h'

/-- `f`, then `g`. Longest match is kept when no character that can continue a word of `f` can
start a word of `g`. -/
@[expose, inline]
public
def seq (f : Lexer L₁) (g : Lexer L₂) (hd : f.follow.Disjoint g.first := by decide) :
    Lexer (Concat L₁ L₂) where
  runN s n := f.runN s n >>= g.runN.uncurry
  munch s n := MaxMunch.seq
    (fun w c x _ h₁ h₂ h₃ => CharSet.Disjoint.elim hd (f.follow_ok w c x h₁ h₂) (g.first_ok h₃))
    (toList ∘ Prod.fst) (toList ∘ Prod.fst) (f.munch s n) (fun p => g.munch p.fst p.snd)
  steps s n _ _ h := match hf : f.runN s n with
    | none => by simp [hf] at h
    | some (t, m) => (f.steps s n hf).trans (g.steps t m (by simpa [hf] using h))
  nullable := f.nullable && g.nullable
  first := f.first ++ cond f.nullable g.first []
  follow := g.follow ++ cond g.nullable f.follow []
  nullable_ok | ⟨[], [], hu, hv, _⟩ => Bool.and_eq_true_iff.mpr ⟨f.nullable_ok hu, g.nullable_ok hv⟩
  first_ok
    | ⟨[], _, hu, hv, rfl⟩ =>
      CharSet.mem_append.mpr $ .inr $ (f.nullable_ok hu).symm.rec (g.first_ok hv)
    | ⟨_ :: _, _, hu, _, e⟩ =>
      CharSet.mem_append.mpr $ .inl $ (List.cons.inj e).left.symm.subst (f.first_ok hu)
  follow_ok
    | _, c, x, ⟨u, v, hu, hv, rfl⟩, ⟨u', v', hu', hv', e⟩ =>
      match u, u', v', List.append_eq_append_iff.mp ((List.append_assoc u v (c :: x)).symm.trans e) with
      | _, _, _, .inl ⟨[], _, rfl⟩ =>
        CharSet.mem_append.mpr $ .inl $ g.follow_ok v c x hv hv'
      | u, _, _, .inl ⟨d :: a, rfl, e₂⟩ =>
        have : f.follow.Mem d := f.follow_ok u d a hu hu'
        match v, hv, e₂ with
        | [], hv, e₂ => CharSet.mem_append.mpr $ .inr $
          (g.nullable_ok hv).symm.rec $ (List.cons.inj e₂).left.symm.subst this
        | _ :: _, hv, e₂ => nomatch
          CharSet.Disjoint.elim hd this $ (List.cons.inj e₂).left.subst (g.first_ok hv)
      | _, _, _, .inr ⟨[], _, rfl⟩ => CharSet.mem_append.mpr $ .inl $ g.follow_ok v c x hv hv'
      | _, u', _, .inr ⟨d :: a, rfl, rfl⟩ => nomatch
        CharSet.Disjoint.elim hd (f.follow_ok u' d a hu' hu) (g.first_ok hv')

/-- Under the conditions of `many`, no character that continues a word of `f` starts a word of
`Star L`. -/
public
theorem follow_star (f : Lexer L) (hn : f.nullable = false) (hd : f.follow.Disjoint f.first)
    (w c x w') (h₁ : L w) (h₂ : L (w ++ c :: x)) (h₃ : Star L (c :: w')) : False :=
  match h₃.head (f.not_nil hn) with
  | ⟨_, _, hc, _⟩ => CharSet.Disjoint.elim hd (f.follow_ok w c x h₁ h₂) (f.first_ok hc)

public
abbrev short (f : Lexer L) (hn : f.nullable = false) {ρ} [FiniteStream ρ Char] : ρ → Nat → ρ × Nat :=
  iterateN f.runN (fun _ _ _ _ => f.shorter hn)

/-- Zero or more words of `f`, read greedily, in a loop that carries the count. Longest match is
kept when `f` cannot match the empty word and no character that can continue a word of `f` can
start one. -/
@[expose, inline]
public
def many (f : Lexer L) (hn : f.nullable = false := by decide)
    (hd : f.follow.Disjoint f.first := by decide) : Lexer (Star L) where
  runN s n := some $ short f hn s n
  munch {ρ} :=
    let motive s (o : Option (ρ × Nat)) := MaxMunch L (toList s) $ o.map (toList ∘ Prod.fst)
    iterateN.induct_unfolding f.runN (fun _ _ _ _ => f.shorter hn)
      (fun s _ (t, _) => MaxMunch (Star L) (toList s) (some (toList t)))
      (fun s m e => e.subst (motive := motive s) (f.munch s m) |>.star_none)
      (fun s m _ _ e => e.subst (motive := motive s) (f.munch s m) |>.star (f.follow_star hn hd))
  steps s m _ _ he := (Option.some.inj he).subst $
    iterateN.induct_unfolding f.runN (fun _ _ _ _ => f.shorter hn)
      (fun s m => (StepRel s m).uncurry)
      (fun _ _ _ => StepRel.refl)
      (fun s m _ _ e => (f.steps s m e).trans)
      s m
  nullable := true
  first := f.first
  follow := f.follow ++ f.first
  nullable_ok _ := rfl
  first_ok h := match h.head (f.not_nil hn) with | ⟨_, _, hc, _⟩ => f.first_ok hc
  follow_ok _ _ _ h h' := CharSet.mem_append.mpr $
    Star.follow (f.not_nil hn) (f.follow_star hn hd) f.follow_ok (fun _ _ => f.first_ok) h h'

/-- The language `f` lexes. -/
public
abbrev Lang (_ : Lexer L) : List Char → Prop := L

/-- The same lexer, for an equivalent language. -/
@[expose, inline]
public
def subst (f : Lexer L₁) (h : ∀ w, L₁ w ↔ L₂ w) : Lexer L₂ :=
  have e : L₁ = L₂ := funext fun w => propext (h w)
  { f with
    munch := e.rec f.munch
    nullable_ok := e.rec f.nullable_ok
    first_ok := e.rec f.first_ok
    follow_ok := e.rec f.follow_ok
  }

/-- The same lexer, run by `r`, which returns what `f.runN` returns: every proof carries over.
This is how a plain loop takes the place of a composition of combinators. -/
@[inline]
public
abbrev refineRunN (f : Lexer L)
    (r : ∀ {ρ : Type} [FiniteStream ρ Char], ρ → Nat → Option (ρ × Nat))
    (heq : ∀ {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat), f.runN s n = r s n) : Lexer L :=
  { f with
    runN := r
    munch s n := (heq s n).rec (f.munch s n)
    steps s n := f.steps s n ∘ (heq s n).trans
  }

section Loops

variable {ρ : Type} [FiniteStream ρ Char]

/-- The longest run of characters satisfying `p`, in a loop that builds no `Option` per
character: what `star p` runs. -/
@[specialize]
public
def scanSat (p : Char → Prop) [DecidablePred p] (s : ρ) (n : Nat) : ρ × Nat :=
  match _h : next? s with
  | some (c, t) => if p c then scanSat p t (n + 1) else (s, n)
  | none => (s, n)
termination_by (toList s).length
decreasing_by exact length_lt _h

/-- `scanSat` is `many (sat p)`: it unfolds as `iterateN (sat p).runN` does. -/
public
theorem scanSat_eq (p : Char → Prop) [DecidablePred p] [CharClass p] :
    ∀ (s : ρ) n, short (sat p) rfl s n = scanSat p s n :=
  iterateN_unique (scanSat p) fun s n =>
  let g := Option.cases (s, n) (scanSat p).uncurry
  scanSat.fun_cases_unfolding p s n (g ((sat p).runN s n) = ·)
    (fun _ _ h hc => congrArg g $ sat.runN_eq_some h hc)
    (fun _ _ h hc => congrArg g $ sat.runN_eq_none h hc)
    (fun h => congrArg g $ show next? s >>= _ = none from h ▸ rfl)

/-- The longest run of characters satisfying `p`, using the unboxed `scanSat` loop. -/
@[expose, inline]
public
def star (p : Char → Prop) [DecidablePred p] [CharClass p] :
    Lexer fun w => ∀ c ∈ w, p c :=
  ((many (sat p) rfl rfl).refineRunN (fun s n => some (scanSat p s n))
    fun s n => congrArg some (scanSat_eq p s n)).subst fun _ => Star.single_iff

/-- A run of the lexer `g`, as a plain function: what `scanSatOr` calls. A `Lexer` passed as a value
would carry its `runN`, a function of the stream's instance, which the compiler lifts out of a
`@[specialize]` definition into an auxiliary one (`…._elam_N`). Another module cannot specialize
that one, so the stream's instance would be passed to it at run time. -/
public
abbrev RunOf (L₂ : List Char → Prop) (gRun : ρ → Nat → Option (ρ × Nat)) : Prop :=
  ∃ g : Lexer L₂, g.nullable = false ∧ ∀ (s : ρ) n, gRun s n = g.runN s n

/-- `gRun`, kept a call: the loop that calls it on a rare branch is specialized without a copy of
`gRun` inside it, which keeps the code the compiler emits small. -/
@[noinline, specialize]
public
def runNCold (gRun : ρ → Nat → Option (ρ × Nat)) (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  gRun s n

/-- `(sat p).orElse g`, repeated, in a loop that builds no `Option` per character: a character of
`p` costs one test, and `g`, run as `gRun`, runs only at a character that satisfies `gFirst`. -/
@[specialize]
public
def scanSatOr (p : Char → Prop) [DecidablePred p] {L₂} (gFirst : Char → Bool)
    (gRun : ρ → Nat → Option (ρ × Nat)) (hg : RunOf L₂ gRun) (s : ρ) (n : Nat) : ρ × Nat :=
  match _h : next? s with
  | some (c, t) =>
    if p c then scanSatOr p gFirst gRun hg t (n + 1)
    else if gFirst c then
      match _hg : runNCold gRun s n with
      | some (t', m') => scanSatOr p gFirst gRun hg t' m'
      | none => (s, n)
    else (s, n)
  | none => (s, n)
termination_by (toList s).length
decreasing_by
  · exact length_lt _h
  · exact hg.elim fun g ⟨hn, e⟩ => g.shorter hn ((e s n).symm.trans _hg)

/-- A lexer finds nothing before a character none of its words starts with. -/
public
theorem runN_eq_none_of_not_first {L} (g : Lexer L) (hn : g.nullable = false) {s t : ρ} {c : Char}
    {n : Nat} (hnext : next? s = some (c, t)) (hc : ¬g.first.Mem c) : g.runN s n = none :=
  match _hg : g.runN s n, g.munch s n with
  | none, _ => rfl
  | some _, m => match m.sound_some with
    | ⟨[], hp, _⟩ => absurd hp (g.not_nil hn)
    | ⟨_ :: _, hp, he⟩ => absurd (Eq.subst (motive := g.first.Mem)
        (List.cons.inj ((toList_of_next? hnext).symm.trans he)).1.symm (g.first_ok hp)) hc

/-- A lexer with no empty word finds nothing at the end of the input. -/
public
theorem runN_eq_none_of_eof {L} (f : Lexer L) (hn : f.nullable = false) {s : ρ} {n : Nat}
    (hnext : next? s = none) : f.runN s n = none :=
  match hg : f.runN s n with
  | none => rfl
  | some _ => absurd (Eq.subst (motive := fun l => _ < l.length) (next?_eq_none.mp hnext)
      (f.shorter hn hg)) (Nat.not_lt_zero _)

/-- `scanSatOr` is `many ((sat p).orElse g)`, given that `gFirst` holds of every character a word
of `g` starts with: it unfolds as `iterateN` of that lexer does. -/
public
theorem scanSatOr_eq (p : Char → Prop) [DecidablePred p] [CharClass p] {L₂}
    (g : Lexer L₂) (hn : g.nullable = false)
    (gFirst : Char → Bool) (hgf : ∀ c, g.first.Mem c → gFirst c = true)
    (hd : (sat p).first.Disjoint g.first) (gRun : ρ → Nat → Option (ρ × Nat))
    (hr : ∀ s n, gRun s n = g.runN s n) :
    ∀ s n, short ((sat p).orElse g rfl hd) hn s n = scanSatOr p gFirst gRun ⟨g, hn, hr⟩ s n :=
  let f := scanSatOr p gFirst gRun ⟨g, hn, hr⟩
  iterateN_unique f fun s n =>
    let k := Option.cases (s, n) f.uncurry
    have unfold (o : Option (ρ × Nat)) (e : ((sat p).orElse g rfl hd).runN s n = o) := congrArg k e
    have orNone {o} (hs : (sat p).runN s n = none) (hg : g.runN s n = o) :=
      unfold o $ (congrArg (· <|> _) hs).trans hg
    scanSatOr.fun_cases_unfolding p gFirst gRun ⟨g, hn, hr⟩ s n
      (k (((sat p).orElse g rfl hd).runN s n) = ·)
      (fun _ _ h hc => unfold _ $ congrArg (· <|> _) (sat.runN_eq_some h hc))
      (fun _ _ h hc _ _ _ e => orNone (sat.runN_eq_none h hc) ((hr s n).symm.trans e))
      (fun _ _ h hc _ e => orNone (sat.runN_eq_none h hc) ((hr s n).symm.trans e))
      (fun c _ h hc hf => orNone (sat.runN_eq_none h hc) (runN_eq_none_of_not_first g hn h (hf ∘ hgf c)))
      (fun h => orNone (runN_eq_none_of_eof (sat p) rfl h) (runN_eq_none_of_eof g hn h))

end Loops

/-- Zero or more of `sat p` or `g`, using the guarded unboxed `scanSatOr` loop. `gRun` runs `g`:
by default `g.runN`, but a lexer used in several places is better given as a definition of its own
(`escapeRunN`), which the compiler specializes once per stream type for all of them. -/
@[expose, inline]
public
def starOr (p : Char → Prop) [DecidablePred p] [CharClass p] {L₂}
    (g : Lexer L₂) (hn : g.nullable = false := by decide)
    (gFirst : Char → Bool)
    (hgFirst : ∀ c, g.first.Mem c → gFirst c = true := by refine CharSet.Mem.of_singletons ?_; decide)
    (hd : (sat p).first.Disjoint g.first := by decide)
    (hff : ((sat p).orElse g rfl hd).follow.Disjoint ((sat p).orElse g rfl hd).first := by decide)
    (gRun : ∀ {ρ : Type} [FiniteStream ρ Char], ρ → Nat → Option (ρ × Nat) := g.runN)
    (hr : ∀ {ρ : Type} [FiniteStream ρ Char] (s : ρ) n, gRun s n = g.runN s n := by intros; rfl) :
    Lexer (Star fun w => Single p w ∨ L₂ w) :=
  (many ((sat p).orElse g rfl hd) hn hff).refineRunN
    (fun s n => some $ scanSatOr p gFirst (gRun · ·) ⟨g, hn, hr⟩ s n)
    (fun s n => congrArg some $ scanSatOr_eq p g hn gFirst hgFirst hd _ hr s n)

public
abbrev opt (f : Lexer L) (hn : f.nullable = false := by decide) :=
  f.orElse eps hn (List.all_eq_true.mpr fun _ _ => rfl)

public
abbrev plus (p : Char → Prop) [DecidablePred p] [CharClass p] := (sat p).seq (star p) rfl

public
abbrev eq (c : Char) := sat (· = c)

/-- Of two runs from the same place, the one that read more, or the first on a tie. -/
@[expose, inline]
public
def pickLonger {ρ : Type} : (a b : Option (ρ × Nat)) → Option (ρ × Nat)
  | a@(some (_, m)), b@(some (_, n)) => if m ≥ n then a else b
  | a@(some _), none => a
  | none, b => b

@[simp]
public
theorem pickLonger_none_left {ρ} (b : Option (ρ × Nat)) : pickLonger none b = b := rfl

@[simp]
public
theorem pickLonger_none_right {ρ} (a : Option (ρ × Nat)) : pickLonger a none = a :=
  a.rec rfl fun _ => rfl

/-- The longer of the matches of `f` and `g`, or `f`'s on a tie: longest match with no side
conditions, at the cost of running both and comparing the counts of characters they read. What
can follow a word is forgotten, so `longest` is for the last step of a lexer. -/
@[expose, inline]
public
def longest (f : Lexer L₁) (g : Lexer L₂) : Lexer fun w => L₁ w ∨ L₂ w where
  runN s n := pickLonger (f.runN s n) (g.runN s n)
  munch {ρ} _ s n := match ef : f.runN s n, eg : g.runN s n, f.munch s n, g.munch s n with
    | none, none, hf, hg => hf.or hg (fun _ => .inr) nofun nofun
    | none, some _, hf, hg => hf.or hg (fun _ => .inr) nofun (⟨·, ·, List.suffix_refl _⟩)
    | some _, none, hf, hg => hf.or hg (fun _ => .inl) (⟨·, ·, List.suffix_refl _⟩) nofun
    | some (t₁, m₁), some (t₂, m₂), hf, hg =>
      let motive (o : Option (ρ × Nat)) := MaxMunch _ (toList s) $ o.map (toList ∘ Prod.fst)
      if hle : m₂ ≤ m₁ then
        (ite_eq_left hle).symm.subst (motive := motive) $
          hf.or hg (fun _ => .inl) (⟨·, ·, List.suffix_refl _⟩)
            fun | _, rfl => ⟨_, rfl, StepRel.suffix_of_le (f.steps s n ef) (g.steps s n eg) hle⟩
      else
        (ite_eq_right hle).symm.subst (motive := motive) $
          hf.or hg (fun _ => .inr)
            (fun | _, rfl => ⟨_, rfl, StepRel.suffix_of_le (g.steps s n eg) (f.steps s n ef)
              (Nat.le_of_not_le hle)⟩)
            (⟨·, ·, List.suffix_refl _⟩)
  steps {_} _ s n {t m} h := match ef : f.runN s n, eg : g.runN s n with
    | none, _ => g.steps s n (by simpa [pickLonger, ef] using h)
    | some (t₁, m₁), none =>
      match (by simpa [pickLonger, ef, eg] using h : t₁ = t ∧ m₁ = m) with
      | ⟨rfl, rfl⟩ => f.steps s n ef
    | some (t₁, m₁), some (t₂, m₂) =>
      if hle : m₂ ≤ m₁ then
        match (by simpa [pickLonger, ef, eg, hle] using h : t₁ = t ∧ m₁ = m) with
        | ⟨rfl, rfl⟩ => f.steps s n ef
      else
        match (by simpa [pickLonger, ef, eg, hle] using h : t₂ = t ∧ m₂ = m) with
        | ⟨rfl, rfl⟩ => g.steps s n eg
  nullable := f.nullable || g.nullable
  first := f.first ++ g.first
  follow := CharSet.univ
  nullable_ok := Bool.or_eq_true_iff.mpr ∘ Or.imp f.nullable_ok g.nullable_ok
  first_ok := CharSet.mem_append.mpr ∘ Or.imp f.first_ok g.first_ok
  follow_ok _ c _ _ _ := CharSet.mem_univ c

/-- A lexer with no empty word reads at least one character. -/
public
theorem lt_runN (f : Lexer L) (hn : f.nullable = false) {ρ : Type} [FiniteStream ρ Char] {s t : ρ}
    {n m : Nat} (h : f.runN s n = some (t, m)) : n < m :=
  have hs := f.steps s n h
  Nat.lt_of_le_of_ne hs.le fun e => match m, hs, e with
    | _, hs, rfl => Nat.lt_irrefl (toList s).length $
      (hs.eq.symm.trans (congrArg (drop s) n.sub_self)).subst
        (motive := fun x => (toList x).length < (toList s).length) (f.shorter hn h)

/-- `sat p` reads one character. -/
public
theorem count_runN {p} [DecidablePred p] [CharClass p] {ρ : Type} [FiniteStream ρ Char]
    {s t : ρ} {m n} (h : (sat p).runN s m = some (t, n)) : m + 1 = n :=
  let ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  let ⟨_, rfl⟩ := Option.ite_none_right_eq_some.mp h
  rfl

/-- `longest f (sat p)` where `f` has no empty word: one character of `p` only when `f` finds
nothing, since any match of `f` is at least as long. Runs `sat p` only then. -/
@[expose, inline]
public
def orFallback (f : Lexer L₁) (p : Char → Prop) [DecidablePred p] [CharClass p]
    (hn : f.nullable = false := by decide) : Lexer fun w => L₁ w ∨ Single p w :=
  (f.longest (sat p)).refineRunN (fun s n => f.runN s n <|> (sat p).runN s n) fun s n =>
    show pickLonger (f.runN s n) ((sat p).runN s n) = (f.runN s n <|> (sat p).runN s n) from
    match hf : f.runN s n with
    | none => rfl
    | some _ => match hs : (sat p).runN s n with
      | none => rfl
      | some _ => ite_eq_left $ (count_runN hs).rec (f.lt_runN hn hf)

/-- The longest of the words `ws`, as in a "one of" rule, read with their trie `t`: pass a
top-level constant for `t`, so the trie is built once. -/
@[expose, inline]
public
def oneOf (ws : List (List Char)) (t : Trie := .ofList ws) (ht : .ofList ws = t := by rfl) :
    Lexer ws.Mem where
  runN s n := Trie.runN s n t
  munch s n :=
    suffices (t.contains · = true) = ws.Mem from this.rec (Trie.munch_runN t s n)
    funext fun w => suffices t.contains w = true ↔ w ∈ ws from propext this
    ht.rec Trie.contains_ofList
  steps := Trie.steps_runN t
  nullable := ws.contains []
  first := ws.filterMap fun w => w.head?.map fun c => (c, c)
  follow := ws.flatten.map fun c => (c, c)
  nullable_ok := ws.elem_iff.mpr
  first_ok {c w} h := ⟨(c, c), ws.mem_filterMap.mpr ⟨c :: w, h, rfl⟩, c.le_refl, c.le_refl⟩
  follow_ok w c x _ h := suffices _ from ⟨(c, c), this, c.le_refl, c.le_refl⟩
    ws.flatten.mem_map_of_mem $ ws.mem_flatten_of_mem h $ w.mem_append_right (.head x)

/-! ### Lexemes and decisions -/

variable {ρ : Type} [FiniteStream ρ Char]

/-- The lexeme that a run `o` of `f` at `origin` gives, if it found one. -/
@[inline]
public
def lexemeOf (f : Lexer L) (origin : ρ) :
    (o : Option (ρ × Nat)) → f.runN origin 0 = o → Option (Lexeme L origin)
  | none, _ => none
  | some (t, m), h =>
    have hs := f.steps origin 0 h
    some {
      after := t
      offset := m
      offset_le := hs.sub_le
      drop_offset := hs.drop_eq
      after_eq := hs.eq.symm
      longest := congrArg (Option.map (toList ∘ Prod.fst)) h |>.subst (f.munch origin 0)
    }

/-- The lexeme of `L` at `origin`, if there is one: its position is built once, from the stream
and count that `runN` returns. -/
@[inline]
public
def lexeme? (f : Lexer L) (origin : ρ) : Option (Lexeme L origin) :=
  f.lexemeOf origin _ rfl

variable {f : Lexer L} {origin : ρ}

/-- Any run of `f` at `origin` gives the lexeme `lexeme?` does. -/
public
theorem lexemeOf_eq : ∀ o h, f.lexemeOf origin o h = f.lexeme? origin
  | _, rfl => rfl

theorem lexemeOf_eq_none : ∀ o h, f.lexemeOf origin o h = none → MaxMunch L (toList origin) none
  | none, h, _ => congrArg (Option.map (toList ∘ Prod.fst)) h |>.subst (f.munch origin 0)

/-- `lexeme?` finds nothing only when no prefix at `origin` is a word of `L`. -/
public
theorem lexeme?_eq_none (h : f.lexeme? origin = none) : MaxMunch L (toList origin) none :=
  lexemeOf_eq_none _ rfl h

/-- The lexeme of a lexer whose language has the empty word: there always is one. -/
@[inline]
public
def lexemeOfEmpty (f : Lexer L) (h : L []) (origin : ρ) : Lexeme L origin :=
  match e : f.lexeme? origin with
  | some t => t
  | none => nomatch (lexeme?_eq_none e).max_none h rfl

/-- **Longest match.** If the first `k` characters at `origin` are a word of `L`, `lexeme?` returns
a lexeme, and by `Lexeme.le_offset` it covers at least those `k` characters. -/
public
theorem lexeme?_longest {k : Nat} (hk : k ≤ (toList origin).length)
    (h : L ((toList origin).take k)) : ∃ t ∈ f.lexeme? origin, k ≤ t.offset :=
  match e : f.lexeme? origin with
  | some t => ⟨t, rfl, t.le_offset hk h⟩
  | none => nomatch (lexeme?_eq_none e).max_none h ((toList origin).take_append_drop k).symm

/-- Whether all of `s` is a word of `L`. -/
@[inline]
public
def accepts (f : Lexer L) (s : ρ) : Bool := (f.runN s 0).casesOn false fun (t, _) => (next? t).isNone

public
theorem accepts_iff (s : ρ) : f.accepts s ↔ L (toList s) :=
  show ((f.runN s 0).casesOn false fun (t, _) => (next? t).isNone) = true ↔ _ from
  have : toList s = toList s ++ [] := (toList s).append_nil.symm
  match f.runN s 0, f.munch s 0 with
  | none, m => {mp := nofun, mpr hp := nomatch m.max_none hp this}
  | some (t, _), m => {
    mp hn := m.sound_some.elim fun p ⟨(hp : L p), e⟩ => show L (toList s) from
      suffices _ from this.symm.subst hp
      calc toList s
       _ = p ++ toList t := e
       _ = p ++ [] := congrArg p.append $ next?_eq_none.mp $ Option.eq_none_of_isNone hn
       _ = p := p.append_nil
    mpr hp :=
      show (next? t).isNone = true from Option.isNone_iff_eq_none.mpr $
      show (next? t) = none from next?_eq_none.mpr $
      show toList t = [] from List.suffix_nil.mp $
      show toList t <:+ [] from m.max_some hp this
  }

end Lexer

end FiniteStream
