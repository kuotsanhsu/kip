module

public import C17.Theory.MaxMunch
public import C17.Impl.CharSet
public import C17.Impl.FiniteStream
public import C17.Impl.Trie

@[expose] public section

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
structure Lexeme (L : List γ → Prop) (origin : ρ) extends Pos origin where
  longest : MaxMunch L (toList origin) (some (toList after))

namespace Lexeme

variable {L : List γ → Prop} {origin : ρ}

/-- The characters of the lexeme: its spelling. -/
abbrev text (t : Lexeme L origin) : List γ := (toList origin).take t.offset

theorem take_offset (t : Lexeme L origin) : L t.text :=
  t.longest.sound_some.elim fun _ ⟨hp, e⟩ =>
    (congrArg L <| List.append_cancel_right <| e.symm.trans <|
      (List.take_append_drop ..).symm.trans (congrArg (_ ++ ·) t.drop_offset)).mp hp

theorem le_offset (t : Lexeme L origin) {k : Nat} (hk : k ≤ (toList origin).length)
    (h : L ((toList origin).take k)) : k ≤ t.offset :=
  Nat.le_of_sub_le_sub_left hk <|
    Nat.le_trans (Nat.le_of_eq (List.length_drop.symm.trans (congrArg List.length t.drop_offset)))
      (Nat.le_trans (t.longest.max_some h (List.take_append_drop ..).symm).length_le
        (Nat.le_of_eq List.length_drop))

/-- The lexeme, then what follows it: all of `origin`. -/
theorem text_append (t : Lexeme L origin) : t.text ++ toList t.after = toList origin :=
  Eq.subst (motive := fun l => t.text ++ l = toList origin) t.drop_offset (List.take_append_drop ..)

/-- The characters of the lexeme, read from `origin` again. -/
@[inline] def read (t : Lexeme L origin) : List γ := FiniteStream.read origin t.offset
theorem read_eq (t : Lexeme L origin) : t.read = t.text := FiniteStream.read_eq origin t.offset

/-- Whether a character of the lexeme satisfies `f`, read from `origin` again, nothing built. -/
@[inline] def any (t : Lexeme L origin) (f : γ → Bool) : Bool :=
  FiniteStream.any origin f t.offset
theorem any_eq (t : Lexeme L origin) (f : γ → Bool) : t.any f = t.text.any f :=
  (FiniteStream.any_eq origin f t.offset).trans (congrArg (List.any · f) (FiniteStream.read_eq ..))

/-- Lexemes are unique: `L` and `origin` determine the offset. -/
theorem offset_eq (t u : Lexeme L origin) : t.offset = u.offset :=
  Nat.le_antisymm (u.le_offset t.offset_le t.take_offset) (t.le_offset u.offset_le u.take_offset)

/-- **Lexemes are unique**: `L` and `origin` determine the lexeme, position and all, so any code
that finds one finds the same as any other (`Pos.ext`). -/
instance : Subsingleton (Lexeme L origin) where
  allEq t u := match t, u, Pos.ext (offset_eq t u) with
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

end Lexeme

/-- What a run of a lexer did, from `s` with count `n` to `t` with count `m`: it read `m - n`
characters, and `t` is `s` after them. -/
structure StepRel (s : ρ) (n : Nat) (t : ρ) (m : Nat) : Prop where
  le : n ≤ m
  sub_le : m - n ≤ (toList s).length
  eq : t = drop s (m - n)

namespace StepRel

variable {s t u : ρ} {n m k : Nat}

theorem drop_eq (h : StepRel s n t m) : (toList s).drop (m - n) = toList t :=
  Eq.subst (motive := fun u => (toList s).drop (m - n) = toList u) h.eq.symm (toList_drop s _).symm

theorem refl (s : ρ) (n : Nat) : StepRel s n s n :=
  ⟨n.le_refl, Nat.le_trans (Nat.le_of_eq n.sub_self) (Nat.zero_le _),
    (congrArg (drop s) n.sub_self).symm⟩

theorem step {c : γ} (h : next? s = some (c, t)) (n : Nat) : StepRel s n t (n + 1) :=
  ⟨n.le_succ, by simp [toList_of_next? h],
    (drop_succ s 0 h).symm.trans (congrArg (drop s) (Nat.add_sub_cancel_left n 1).symm)⟩

theorem trans (h₁ : StepRel s n t m) (h₂ : StepRel t m u k) : StepRel s n u k :=
  have h₁le := h₁.le
  have h₂le := h₂.le
  have h₁len := h₁.sub_le
  have h₂len := h₂.sub_le
  have hsub : k - n = (m - n) + (k - m) := by omega
  have hlen : (toList t).length = (toList s).length - (m - n) :=
    (congrArg List.length h₁.drop_eq.symm).trans List.length_drop
  ⟨Nat.le_trans h₁le h₂le, by omega, h₂.eq.trans <| (congrArg (drop · (k - m)) h₁.eq).trans <|
    (drop_add s _ _).symm.trans (congrArg (drop s) hsub.symm)⟩

/-- Of two runs from the same place, the one that read more has the shorter rest. -/
theorem suffix_of_le {m₁ m₂ : Nat} (h₁ : StepRel s n t m₁) (h₂ : StepRel s n u m₂)
    (hle : m₂ ≤ m₁) : toList t <:+ toList u :=
  have h₂le := h₂.le
  have hsub : m₁ - n = (m₂ - n) + (m₁ - m₂) := by omega
  Eq.subst (motive := (· <:+ toList u))
    (h₁.drop_eq.symm.trans <| (congrArg (List.drop · (toList s)) hsub).trans <|
      List.drop_drop.symm.trans (congrArg (List.drop (m₁ - m₂)) h₂.drop_eq)).symm
    ((toList u).drop_suffix (m₁ - m₂))

end StepRel

/-- Take steps while `f` succeeds, carrying the count; each step must shorten the stream. A tail
call, so a loop. -/
@[inline] def iterateN (f : ρ → Nat → Option (ρ × Nat))
    (hf : ∀ s n t m, f s n = some (t, m) → (toList t).length < (toList s).length)
    (s : ρ) (n : Nat) : ρ × Nat :=
  match _h : f s n with
  | some (t, m) => iterateN f hf t m
  | none => (s, n)
termination_by (toList s).length
decreasing_by exact hf s n t m _h

/-- **A loop is its unfolding**: a function that unfolds as `iterateN f` does is `iterateN f`. This
is how a hand-written loop is shown to run as a composition of combinators. -/
theorem iterateN_unique {f : ρ → Nat → Option (ρ × Nat)} {hf} (r : ρ → Nat → ρ × Nat)
    (h : ∀ s n, r s n = (f s n).elim (s, n) fun p => r p.1 p.2) (s : ρ) (n : Nat) :
    r s n = iterateN f hf s n :=
  iterateN.induct_unfolding f hf (fun s n x => r s n = x)
    (fun s n _ _ e ih => (h s n).trans <| (congrArg
      (fun o : Option (ρ × Nat) => o.elim (s, n) fun p => r p.1 p.2) e).trans ih)
    (fun s n e => (h s n).trans
      (congrArg (fun o : Option (ρ × Nat) => o.elim (s, n) fun p => r p.1 p.2) e)) s n

end

/-! ## Words of a trie -/

namespace Trie

variable {ρ : Type} [FiniteStream ρ Char]

/-- The longest prefix of `s` in `t`, adding the characters read to `n`. Not tail recursive: meant
for short words. -/
@[specialize] def runN (t : Trie) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  match t with
  | .node a [] => bif a then some (s, n) else none
  | .node a cs =>
    (match _h : next? s with
     | some (c, s') => (cs.lookup c).bind fun t' => runN t' s' (n + 1)
     | none => none).or (bif a then some (s, n) else none)
termination_by (toList s).length
decreasing_by exact length_lt _h

private theorem map_or_bif {a : Bool} {s : ρ} {n : Nat} : ∀ o : Option (ρ × Nat),
    (o.or (bif a then some (s, n) else none)).map (fun p : ρ × Nat => toList p.1) =
      (o.map fun p : ρ × Nat => toList p.1).or (bif a then some (toList s) else none) :=
  match a with
  | true => fun | none | some _ => rfl
  | false => fun | none | some _ => rfl

theorem munch_runN : ∀ (t : _root_.Trie) (s : ρ) (n : Nat),
    MaxMunch (t.contains · = true) (toList s) ((runN t s n).map fun p => toList p.1) :=
  runN.induct_unfolding
    (fun t s _ r => MaxMunch (t.contains · = true) (toList s) (r.map fun p => toList p.1))
    (fun _ _ => ⟨fun | _, rfl => ⟨[], rfl, rfl⟩,
      fun | [], _, _, e => ⟨_, rfl, [], e⟩ | _ :: _, _, h, _ => nomatch h⟩)
    (fun _ _ => ⟨nofun, fun | [], _, h, _ => nomatch h | _ :: _, _, h, _ => nomatch h⟩)
    fun s n a cs _ ih => Eq.subst (motive := MaxMunch _ (toList s)) (map_or_bif _).symm <|
      match h : next? s with
      | some (c, s') =>
        have step (o : Option _root_.Trie) (hl : cs.lookup c = o) (hm : MaxMunch
            (fun w => (_root_.Trie.node a cs).contains w) (c :: toList s')
            (((o.bind fun t' => runN t' s' (n + 1)).map fun p : ρ × Nat => toList p.1).or
              (bif a then some (c :: toList s') else none))) :
            MaxMunch _ (toList s) ((((cs.lookup c).bind fun t' => runN t' s' (n + 1)).map
              fun p : ρ × Nat => toList p.1).or (bif a then some (toList s) else none)) :=
          Eq.subst (motive := fun l => MaxMunch _ l
              ((((cs.lookup c).bind fun t' => runN t' s' (n + 1)).map
                fun p : ρ × Nat => toList p.1).or (bif a then some l else none)))
            (toList_of_next? h).symm (Eq.subst (motive := fun o => MaxMunch
              (fun w => (_root_.Trie.node a cs).contains w) (c :: toList s')
              (((o.bind fun t' => runN t' s' (n + 1)).map fun p : ρ × Nat => toList p.1).or
                (bif a then some (c :: toList s') else none)))
              hl.symm hm)
        match hl : cs.lookup c with
        | some t' => step _ hl <| (ih c s' h t').cons
            (fun _ => by simp [_root_.Trie.contains, _root_.Trie.next, hl]) .rfl
        | none => step _ hl <| MaxMunch.empty.cons
            (fun _ => by simp [_root_.Trie.contains, _root_.Trie.next, hl]) .rfl
      | none => Eq.subst (motive := fun l => MaxMunch _ l
            ((none : Option (List Char)).or (bif a then some l else none)))
          (next?_eq_none.mp h).symm (MaxMunch.nil .rfl)

/-- From a trie without the empty word, the run is its child's at the first character. -/
theorem runN_of_next? {t : _root_.Trie} (ha : t.accept = false) {s s' : ρ} {c : Char} {n : Nat}
    (h : next? s = some (c, s')) : runN t s n = (t.next c).bind fun t' => runN t' s' (n + 1) :=
  runN.induct_unfolding (motive := fun t s n r => t.accept = false → ∀ {c s'},
      next? s = some (c, s') → r = (t.next c).bind fun t' => runN t' s' (n + 1))
    (fun _ _ ha => nomatch (ha : true = false))
    (fun _ _ _ _ _ _ => rfl)
    (fun s _ a _ _ _ ha _ _ h => match h' : next? s with
      | some (_, _) => match Option.some.inj (h'.symm.trans h) with
        | rfl => match a, ha with | false, _ => Option.or_none
      | none => nomatch h'.symm.trans h)
    t s n ha h

private theorem steps_cond {a : Bool} {s u : ρ} {n m : Nat} :
    (bif a then some (s, n) else none) = some (u, m) → StepRel s n u m :=
  match a with
  | false => nofun
  | true => fun h => match Option.some.inj h with | rfl => StepRel.refl s n

theorem steps_runN : ∀ (t : _root_.Trie) (s : ρ) (n : Nat) {u m},
    runN t s n = some (u, m) → StepRel s n u m :=
  runN.induct_unfolding (fun _ s n r => ∀ {u m}, r = some (u, m) → StepRel s n u m)
    (fun s n _ _ h => match Option.some.inj h with | rfl => StepRel.refl s n) (fun _ _ _ _ => nofun)
    fun s n a cs _ ih => match h : next? s with
      | some (c, s') => fun hr =>
        have key : ∀ {u m} (o : Option (ρ × Nat)),
            (cs.lookup c).bind (fun t' => runN t' s' (n + 1)) = o →
            o.or (bif a then some (s, n) else none) = some (u, m) → StepRel s n u m
          | _, _, some _, e, hr => match Option.bind_eq_some_iff.mp e with
            | ⟨t', _, hr'⟩ => Eq.subst (motive := fun q : ρ × Nat => StepRel s n q.1 q.2)
                (Option.some.inj hr) ((StepRel.step h n).trans (ih c s' h t' hr'))
          | _, _, none, _, hr => steps_cond hr
        key _ rfl hr
      | none => steps_cond

end Trie

/-! ## Lexers -/

/-- A lexer for `L`: code that steps past the longest prefix in `L`, its proof, and what can start
and continue a word of `L`, to check that lexers compose without losing longest match. -/
structure Lexer (L : List Char → Prop) where
  /-- The stream after the longest prefix in `L`, and `n` plus the characters it holds. -/
  runN {ρ : Type} [FiniteStream ρ Char] : ρ → Nat → Option (ρ × Nat)
  munch {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    MaxMunch L (toList s) ((runN s n).map fun p => toList p.1)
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
@[inline] def run (f : Lexer L) {ρ : Type} [FiniteStream ρ Char] (s : ρ) : Option ρ :=
  (f.runN s 0).map Prod.fst

theorem not_nil (f : Lexer L) (hn : f.nullable = false) : ¬L [] :=
  fun h => nomatch hn.symm.trans (f.nullable_ok h)

/-- A lexer that cannot match the empty word moves forward. -/
theorem shorter (f : Lexer L) (hn : f.nullable = false) {ρ} [FiniteStream ρ Char] {s t : ρ}
    {n m : Nat} (h : f.runN s n = some (t, m)) : (toList t).length < (toList s).length :=
  match f.runN s n, f.munch s n, h with
  | _, m, rfl => match m.sound_some with
    | ⟨[], hp, _⟩ => absurd hp (f.not_nil hn)
    | ⟨_ :: p, _, e⟩ => Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (List.suffix_append p _).length_le)
      (congrArg List.length e).symm

/-- One character satisfying `p`. -/
@[inline] def sat (p : Char → Prop) [DecidablePred p] [CharClass p] : Lexer (Single p) where
  runN s n := match next? s with
    | some (c, t) => if p c then some (t, n + 1) else none
    | none => none
  munch {ρ} _ s n := match next? s, toList_eq s with
    | none, e => ⟨nofun, fun | _, _, ⟨_, _, rfl⟩, e' => nomatch e.symm.trans e'⟩
    | some (c, t), e => show MaxMunch _ _
        ((if p c then some (t, n + 1) else none).map fun q : ρ × Nat => toList q.1) from
      if hc : p c then Eq.subst (motive := fun o : Option (ρ × Nat) =>
          MaxMunch (Single p) (toList s) (o.map fun q : ρ × Nat => toList q.1))
        (ite_eq_left hc).symm
        ⟨fun | _, rfl => ⟨[c], ⟨c, hc, rfl⟩, e⟩,
          fun | _, _, ⟨_, _, rfl⟩, e' => ⟨_, rfl, [], (List.cons.inj (e.symm.trans e')).2⟩⟩
      else Eq.subst (motive := fun o : Option (ρ × Nat) =>
          MaxMunch (Single p) (toList s) (o.map fun q : ρ × Nat => toList q.1))
        (ite_eq_right hc).symm
        ⟨nofun, fun
          | _, _, ⟨_, hd, rfl⟩, e' =>
            (hc (Eq.mp (congrArg p (List.cons.inj (e.symm.trans e')).1.symm) hd)).elim⟩
  steps {ρ} _ s n := fun {t m} h => match hn : next? s with
    | none => by simp [hn] at h
    | some (c, s') =>
      if hc : p c then
        Eq.subst (motive := fun q : ρ × Nat => StepRel s n q.1 q.2)
          (Option.some.inj (by simpa [hn, hc] using h : some (s', n + 1) = some (t, m)))
          (StepRel.step hn n)
      else by simp [hn, hc] at h
  nullable := false
  first := CharClass.ranges p
  follow := []
  nullable_ok := nofun
  first_ok
    | ⟨_, hd, e⟩ =>
      Eq.mp (congrArg (CharClass.ranges p).Mem (List.cons.inj e).1.symm) (CharClass.mem _ hd)
  follow_ok | _, _, _, ⟨_, _, rfl⟩, ⟨_, _, e⟩ => nomatch e

/-- The empty word. -/
@[inline] def eps : Lexer (· = []) where
  runN s n := some (s, n)
  munch _ _ := ⟨fun | _, rfl => ⟨[], rfl, rfl⟩, fun | _, _, rfl, e => ⟨_, rfl, [], e⟩⟩
  steps s n := fun {_ _} h => match Option.some.inj h with | rfl => StepRel.refl s n
  nullable := true
  first := []
  follow := []
  nullable_ok _ := rfl
  first_ok := nofun
  follow_ok | _, _, _, rfl => nofun

/-- `f`, or else `g`. Longest match is kept when `f` cannot match the empty word and no
character can start both. -/
@[inline] def orElse (f : Lexer L₁) (g : Lexer L₂) (hn : f.nullable = false := by decide)
    (hd : f.first.Disjoint g.first := by decide) : Lexer fun w => L₁ w ∨ L₂ w where
  runN s n := f.runN s n <|> g.runN s n
  munch {ρ} _ s n :=
    MaxMunch.orElse (fun p : ρ × Nat => toList p.1) (f.munch s n) (g.munch s n) (f.not_nil hn)
      (fun _ _ _ h₁ h₂ => CharSet.Disjoint.elim hd (f.first_ok h₁) (g.first_ok h₂))
  steps {ρ} _ s n := fun {t m} h => match hf : f.runN s n with
    | some q => Eq.subst (motive := fun r : ρ × Nat => StepRel s n r.1 r.2)
        (Option.some.inj (by simpa [hf] using h : some q = some (t, m))) (f.steps s n hf)
    | none => g.steps s n (by simpa [hf] using h)
  nullable := g.nullable
  first := f.first ++ g.first
  follow := f.follow ++ g.follow ++ if g.nullable then f.first else []
  nullable_ok | .inl h => absurd h (f.not_nil hn) | .inr h => g.nullable_ok h
  first_ok
    | .inl h => CharSet.mem_append.mpr (.inl (f.first_ok h))
    | .inr h => CharSet.mem_append.mpr (.inr (g.first_ok h))
  follow_ok
    | w, c, x, .inl h, .inl h' =>
      CharSet.mem_append.mpr (.inl (CharSet.mem_append.mpr (.inl (f.follow_ok w c x h h'))))
    | [], _, _, .inl h, .inr _ => absurd h (f.not_nil hn)
    | _ :: _, _, _, .inl h, .inr h' =>
      (CharSet.Disjoint.elim hd (f.first_ok h) (g.first_ok h')).elim
    | [], _, _, .inr h, .inl h' => CharSet.mem_append.mpr (.inr (Eq.subst
        (motive := fun b => CharSet.Mem (if b then f.first else []) _) (g.nullable_ok h).symm
        (f.first_ok h')))
    | _ :: _, _, _, .inr h, .inl h' =>
      (CharSet.Disjoint.elim hd (f.first_ok h') (g.first_ok h)).elim
    | w, c, x, .inr h, .inr h' =>
      CharSet.mem_append.mpr (.inl (CharSet.mem_append.mpr (.inr (g.follow_ok w c x h h'))))

/-- `f`, then `g`. Longest match is kept when no character that can continue a word of `f` can
start a word of `g`. -/
@[inline] def seq (f : Lexer L₁) (g : Lexer L₂) (hd : f.follow.Disjoint g.first := by decide) :
    Lexer (Concat L₁ L₂) where
  runN s n := (f.runN s n).bind fun p => g.runN p.1 p.2
  munch {ρ} _ s n := MaxMunch.seq
    (fun w c x _ h₁ h₂ h₃ => CharSet.Disjoint.elim hd (f.follow_ok w c x h₁ h₂) (g.first_ok h₃))
    (fun p : ρ × Nat => toList p.1) (fun p : ρ × Nat => toList p.1)
    (f.munch s n) (fun p : ρ × Nat => g.munch p.1 p.2)
  steps s n := fun {_ _} h => match hf : f.runN s n with
    | none => by simp [hf] at h
    | some (t, m) => (f.steps s n hf).trans (g.steps t m (by simpa [hf] using h))
  nullable := f.nullable && g.nullable
  first := f.first ++ if f.nullable then g.first else []
  follow := g.follow ++ if g.nullable then f.follow else []
  nullable_ok | ⟨[], [], hu, hv, _⟩ => Bool.and_eq_true_iff.mpr ⟨f.nullable_ok hu, g.nullable_ok hv⟩
  first_ok
    | ⟨[], _, hu, hv, rfl⟩ => CharSet.mem_append.mpr (.inr (Eq.subst
        (motive := fun b => CharSet.Mem (if b then g.first else []) _) (f.nullable_ok hu).symm
        (g.first_ok hv)))
    | ⟨_ :: _, _, hu, _, e⟩ => CharSet.mem_append.mpr (.inl
        (Eq.subst (motive := f.first.Mem) (List.cons.inj e).1.symm (f.first_ok hu)))
  follow_ok
    | _, c, x, ⟨u, v, hu, hv, rfl⟩, ⟨u', _, hu', hv', e⟩ =>
      match List.append_eq_append_iff.mp ((List.append_assoc u v (c :: x)).symm.trans e) with
      | .inl ⟨[], _, e₂⟩ =>
        CharSet.mem_append.mpr (.inl (g.follow_ok v c x hv (Eq.subst (motive := L₂) e₂.symm hv')))
      | .inl ⟨d :: a, e₁, e₂⟩ =>
        have hfd := f.follow_ok u d a hu (Eq.subst (motive := L₁) e₁ hu')
        match v, hv, e₂ with
        | [], hv, e₂ => CharSet.mem_append.mpr (.inr (Eq.subst
            (motive := fun b => CharSet.Mem (if b then f.follow else []) _) (g.nullable_ok hv).symm
            (Eq.subst (motive := f.follow.Mem) (List.cons.inj e₂).1.symm hfd)))
        | _ :: _, hv, e₂ => (CharSet.Disjoint.elim hd hfd
            (Eq.subst (motive := g.first.Mem) (List.cons.inj e₂).1 (g.first_ok hv))).elim
      | .inr ⟨[], _, e₂⟩ =>
        CharSet.mem_append.mpr (.inl (g.follow_ok v c x hv (Eq.subst (motive := L₂) e₂ hv')))
      | .inr ⟨d :: a, e₁, e₂⟩ =>
        (CharSet.Disjoint.elim hd (f.follow_ok u' d a hu' (Eq.subst (motive := L₁) e₁ hu))
          (g.first_ok (Eq.subst (motive := L₂) e₂ hv'))).elim

/-- Under the conditions of `many`, no character that continues a word of `f` starts a word of
`Star L`. -/
theorem follow_star (f : Lexer L) (hn : f.nullable = false) (hd : f.follow.Disjoint f.first)
    (w c x w') (h₁ : L w) (h₂ : L (w ++ c :: x)) (h₃ : Star L (c :: w')) : False :=
  match h₃.head (f.not_nil hn) with
  | ⟨_, _, hc, _⟩ => CharSet.Disjoint.elim hd (f.follow_ok w c x h₁ h₂) (f.first_ok hc)

/-- Zero or more words of `f`, read greedily, in a loop that carries the count. Longest match is
kept when `f` cannot match the empty word and no character that can continue a word of `f` can
start one. -/
@[inline] def many (f : Lexer L) (hn : f.nullable = false := by decide)
    (hd : f.follow.Disjoint f.first := by decide) : Lexer (Star L) where
  runN s n := some (iterateN f.runN (fun _ _ _ _ => f.shorter hn) s n)
  munch s n := iterateN.induct_unfolding f.runN (fun _ _ _ _ => f.shorter hn)
    (fun s _ r => MaxMunch (Star L) (toList s) (some (toList r.1)))
    (fun s n _ _ e ih => (Eq.subst (motive := fun o => MaxMunch L _ (o.map fun p => toList p.1)) e
      (f.munch s n)).star (f.follow_star hn hd) ih)
    (fun s n e => (Eq.subst (motive := fun o => MaxMunch L _ (o.map fun p => toList p.1)) e
      (f.munch s n)).star_none) s n
  steps s n := fun {_ _} he =>
    Eq.subst (motive := fun p => StepRel s n p.1 p.2) (Option.some.inj he) <|
      iterateN.induct_unfolding f.runN (fun _ _ _ _ => f.shorter hn)
        (fun s n r => StepRel s n r.1 r.2)
        (fun s n _ _ e ih => (f.steps s n e).trans ih) (fun s n _ => StepRel.refl s n) s n
  nullable := true
  first := f.first
  follow := f.follow ++ f.first
  nullable_ok _ := rfl
  first_ok h := match h.head (f.not_nil hn) with | ⟨_, _, hc, _⟩ => f.first_ok hc
  follow_ok _ _ _ h h' := CharSet.mem_append.mpr <|
    Star.follow (f.not_nil hn) (f.follow_star hn hd) f.follow_ok (fun _ _ => f.first_ok) h h'

/-- The language `f` lexes. -/
abbrev Lang (_ : Lexer L) : List Char → Prop := L

/-- The same lexer, for an equivalent language. -/
@[inline] def subst (f : Lexer L₁) (h : ∀ w, L₁ w ↔ L₂ w) : Lexer L₂ :=
  have e : L₁ = L₂ := funext fun w => propext (h w)
  { f with
      munch := e.rec f.munch, nullable_ok := e.rec f.nullable_ok
      first_ok := e.rec f.first_ok, follow_ok := e.rec f.follow_ok }

/-- The same lexer, run by `r`, which returns what `f.runN` returns: every proof carries over.
This is how a plain loop takes the place of a composition of combinators. -/
@[inline] abbrev refineRunN (f : Lexer L)
    (r : ∀ {ρ : Type} [FiniteStream ρ Char], ρ → Nat → Option (ρ × Nat))
    (heq : ∀ {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat), r s n = f.runN s n) : Lexer L :=
  { f with
    runN := r
    munch := fun s n => Eq.subst (motive := fun o => MaxMunch L _ (o.map fun p => toList p.1))
      (heq s n).symm (f.munch s n)
    steps := fun {_} _ s n {_ _} h => f.steps s n ((heq s n).symm.trans h) }

section Loops

variable {ρ : Type} [FiniteStream ρ Char]

/-- The longest run of characters satisfying `p`, in a loop that builds no `Option` per
character: what `star p` runs. -/
@[specialize] def scanSat (p : Char → Prop) [DecidablePred p] (s : ρ) (n : Nat) : ρ × Nat :=
  match _h : next? s with
  | some (c, t) => if p c then scanSat p t (n + 1) else (s, n)
  | none => (s, n)
termination_by (toList s).length
decreasing_by exact length_lt _h

/-- `scanSat` is `many (sat p)`: it unfolds as `iterateN (sat p).runN` does. -/
theorem scanSat_eq (p : Char → Prop) [DecidablePred p] [CharClass p] (s : ρ) (n : Nat) :
    scanSat p s n = iterateN (sat p).runN (fun _ _ _ _ => (sat p).shorter rfl) s n :=
  iterateN_unique (scanSat p) (fun s n => scanSat.fun_cases_unfolding p s n
    (fun x => x = ((sat p).runN s n).elim (s, n) fun q => scanSat p q.1 q.2)
    (fun c t h hc =>
      (congrArg (fun o : Option (ρ × Nat) => o.elim (s, n) fun q => scanSat p q.1 q.2)
        (by simp [sat, h, hc] : (sat p).runN s n = some (t, n + 1))).symm)
    (fun c t h hc =>
      (congrArg (fun o : Option (ρ × Nat) => o.elim (s, n) fun q => scanSat p q.1 q.2)
        (by simp [sat, h, hc] : (sat p).runN s n = none)).symm)
    (fun h => (congrArg (fun o : Option (ρ × Nat) => o.elim (s, n) fun q => scanSat p q.1 q.2)
      (by simp [sat, h] : (sat p).runN s n = none)).symm)) s n

/-- The longest run of characters satisfying `p`, using the unboxed `scanSat` loop. -/
@[inline] def star (p : Char → Prop) [DecidablePred p] [CharClass p] :
    Lexer fun w => ∀ c ∈ w, p c :=
  ((many (sat p) rfl rfl).refineRunN (fun s n => some (scanSat p s n))
    fun s n => congrArg some (scanSat_eq p s n)).subst fun _ => Star.single_iff

/-- A run of the lexer `g`, as a plain function: what `scanSatOr` calls. A `Lexer` passed as a value
would carry its `runN`, a function of the stream's instance, which the compiler lifts out of a
`@[specialize]` definition into an auxiliary one (`…._elam_N`). Another module cannot specialize
that one, so the stream's instance would be passed to it at run time. -/
abbrev RunOf (L₂ : List Char → Prop) (gRun : ρ → Nat → Option (ρ × Nat)) : Prop :=
  ∃ g : Lexer L₂, g.nullable = false ∧ ∀ (s : ρ) n, gRun s n = g.runN s n

/-- `gRun`, kept a call: the loop that calls it on a rare branch is specialized without a copy of
`gRun` inside it, which keeps the code the compiler emits small. -/
@[noinline, specialize] def runNCold (gRun : ρ → Nat → Option (ρ × Nat)) (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  gRun s n

/-- `(sat p).orElse g`, repeated, in a loop that builds no `Option` per character: a character of
`p` costs one test, and `g`, run as `gRun`, runs only at a character that satisfies `gFirst`. -/
@[specialize] def scanSatOr (p : Char → Prop) [DecidablePred p] {L₂} (gFirst : Char → Bool)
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
theorem runN_eq_none_of_not_first {L} (g : Lexer L) (hn : g.nullable = false) {s t : ρ} {c : Char}
    {n : Nat} (hnext : next? s = some (c, t)) (hc : ¬g.first.Mem c) : g.runN s n = none :=
  match _hg : g.runN s n, g.munch s n with
  | none, _ => rfl
  | some _, m => match m.sound_some with
    | ⟨[], hp, _⟩ => absurd hp (g.not_nil hn)
    | ⟨_ :: _, hp, he⟩ => absurd (Eq.subst (motive := g.first.Mem)
        (List.cons.inj ((toList_of_next? hnext).symm.trans he)).1.symm (g.first_ok hp)) hc

/-- A lexer with no empty word finds nothing at the end of the input. -/
theorem runN_eq_none_of_eof {L} (f : Lexer L) (hn : f.nullable = false) {s : ρ} {n : Nat}
    (hnext : next? s = none) : f.runN s n = none :=
  match hg : f.runN s n with
  | none => rfl
  | some _ => absurd (Eq.subst (motive := fun l => _ < l.length) (next?_eq_none.mp hnext)
      (f.shorter hn hg)) (Nat.not_lt_zero _)

/-- `scanSatOr` is `many ((sat p).orElse g)`, given that `gFirst` holds of every character a word
of `g` starts with: it unfolds as `iterateN` of that lexer does. -/
theorem scanSatOr_eq (p : Char → Prop) [DecidablePred p] [CharClass p] {L₂} (gFirst : Char → Bool)
    (g : Lexer L₂) (hn : g.nullable = false) (hgf : ∀ c, g.first.Mem c → gFirst c = true)
    (hd : (sat p).first.Disjoint g.first) (gRun : ρ → Nat → Option (ρ × Nat))
    (hr : ∀ s n, gRun s n = g.runN s n) (s : ρ) (n : Nat) :
    scanSatOr p gFirst gRun ⟨g, hn, hr⟩ s n =
      iterateN ((sat p).orElse g rfl hd).runN
        (fun _ _ _ _ => ((sat p).orElse g rfl hd).shorter hn) s n :=
  iterateN_unique (scanSatOr p gFirst gRun ⟨g, hn, hr⟩) (fun s n =>
    have unfold {r : Option (ρ × Nat)} (e : ((sat p).orElse g rfl hd).runN s n = r) :
        r.elim (s, n) (fun q => scanSatOr p gFirst gRun ⟨g, hn, hr⟩ q.1 q.2) =
          (((sat p).orElse g rfl hd).runN s n).elim (s, n)
            fun q => scanSatOr p gFirst gRun ⟨g, hn, hr⟩ q.1 q.2 :=
      (congrArg (fun o : Option (ρ × Nat) =>
        o.elim (s, n) fun q => scanSatOr p gFirst gRun ⟨g, hn, hr⟩ q.1 q.2) e).symm
    scanSatOr.fun_cases_unfolding p gFirst gRun ⟨g, hn, hr⟩ s n
      (fun x => x = (((sat p).orElse g rfl hd).runN s n).elim (s, n)
        fun q => scanSatOr p gFirst gRun ⟨g, hn, hr⟩ q.1 q.2)
      (fun c t h hc => unfold (r := some (t, n + 1)) (by simp [orElse, sat, h, hc]))
      (fun c t h hc _ t' m' hg =>
        unfold (r := some (t', m')) (by simpa [orElse, sat, h, hc, runNCold, hr] using hg))
      (fun c t h hc _ hg =>
        unfold (r := none) (by simpa [orElse, sat, h, hc, runNCold, hr] using hg))
      (fun c t h hc hf => unfold (r := none) (by
        simp [orElse, sat, h, hc, runN_eq_none_of_not_first g hn h (fun hm => hf (hgf c hm))]))
      (fun h => unfold (r := none) (by simp [orElse, sat, h, runN_eq_none_of_eof g hn h]))) s n

end Loops

/-- Zero or more of `sat p` or `g`, using the guarded unboxed `scanSatOr` loop. `gRun` runs `g`:
by default `g.runN`, but a lexer used in several places is better given as a definition of its own
(`escapeRunN`), which the compiler specializes once per stream type for all of them. -/
@[inline] def starOr (p : Char → Prop) [DecidablePred p] [CharClass p] {L₂} (gFirst : Char → Bool)
    (g : Lexer L₂)
    (hn : g.nullable = false := by decide) (hgFirst : ∀ c, g.first.Mem c → gFirst c = true)
    (hd : (sat p).first.Disjoint g.first := by decide)
    (hff : ((sat p).orElse g rfl hd).follow.Disjoint ((sat p).orElse g rfl hd).first := by
      decide)
    (gRun : ∀ {ρ : Type} [FiniteStream ρ Char], ρ → Nat → Option (ρ × Nat) := fun s n => g.runN s n)
    (hr : ∀ {ρ : Type} [FiniteStream ρ Char] (s : ρ) n, gRun s n = g.runN s n := by
      intros; rfl) :
    Lexer (Star fun w => Single p w ∨ L₂ w) :=
  (many ((sat p).orElse g rfl hd) hn hff).refineRunN
    (fun s n => some (scanSatOr p gFirst (gRun · ·) ⟨g, hn, hr⟩ s n))
    fun s n => congrArg some (scanSatOr_eq p gFirst g hn hgFirst hd _ hr s n)

abbrev opt (f : Lexer L) (hn : f.nullable = false := by decide) :=
  f.orElse eps hn (List.all_eq_true.mpr fun _ _ => rfl)

abbrev plus (p : Char → Prop) [DecidablePred p] [CharClass p] := (sat p).seq (star p) rfl

abbrev eq (c : Char) := sat (· = c)

/-- Of two runs from the same place, the one that read more, or the first on a tie. -/
@[inline] def pickLonger {ρ : Type} (a b : Option (ρ × Nat)) : Option (ρ × Nat) :=
  match a, b with
  | some (t₁, m₁), some (t₂, m₂) => if m₂ ≤ m₁ then some (t₁, m₁) else some (t₂, m₂)
  | some p, none => some p
  | none, b => b

@[simp] theorem pickLonger_none_left {ρ} (b : Option (ρ × Nat)) : pickLonger none b = b := rfl
@[simp] theorem pickLonger_none_right {ρ} : ∀ a : Option (ρ × Nat), pickLonger a none = a
  | none | some _ => rfl

/-- The longer of the matches of `f` and `g`, or `f`'s on a tie: longest match with no side
conditions, at the cost of running both and comparing the counts of characters they read. What
can follow a word is forgotten, so `longest` is for the last step of a lexer. -/
@[inline] def longest (f : Lexer L₁) (g : Lexer L₂) : Lexer fun w => L₁ w ∨ L₂ w where
  runN s n := pickLonger (f.runN s n) (g.runN s n)
  munch {ρ} _ s n := match ef : f.runN s n, eg : g.runN s n, f.munch s n, g.munch s n with
    | none, none, hf, hg => hf.or hg (fun _ => .inr) nofun nofun
    | none, some _, hf, hg => hf.or hg (fun _ => .inr) nofun (⟨·, ·, List.suffix_refl _⟩)
    | some _, none, hf, hg => hf.or hg (fun _ => .inl) (⟨·, ·, List.suffix_refl _⟩) nofun
    | some (t₁, m₁), some (t₂, m₂), hf, hg =>
      if hle : m₂ ≤ m₁ then
        Eq.subst (motive := fun o : Option (ρ × Nat) => MaxMunch _ _ (o.map fun p => toList p.1))
          (ite_eq_left hle).symm <|
          hf.or hg (fun _ => .inl) (⟨·, ·, List.suffix_refl _⟩)
            fun | _, rfl => ⟨_, rfl, StepRel.suffix_of_le (f.steps s n ef) (g.steps s n eg) hle⟩
      else
        Eq.subst (motive := fun o : Option (ρ × Nat) => MaxMunch _ _ (o.map fun p => toList p.1))
          (ite_eq_right hle).symm <|
          hf.or hg (fun _ => .inr)
            (fun | _, rfl => ⟨_, rfl, StepRel.suffix_of_le (g.steps s n eg) (f.steps s n ef)
              (Nat.le_of_not_le hle)⟩)
            (⟨·, ·, List.suffix_refl _⟩)
  steps s n := fun {t m} h => match ef : f.runN s n, eg : g.runN s n with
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
  nullable_ok
    | .inl h => Bool.or_eq_true_iff.mpr (.inl (f.nullable_ok h))
    | .inr h => Bool.or_eq_true_iff.mpr (.inr (g.nullable_ok h))
  first_ok
    | .inl h => CharSet.mem_append.mpr (.inl (f.first_ok h))
    | .inr h => CharSet.mem_append.mpr (.inr (g.first_ok h))
  follow_ok _ c _ _ _ := CharSet.mem_univ c

/-- A lexer with no empty word reads at least one character. -/
theorem lt_runN (f : Lexer L) (hn : f.nullable = false) {ρ : Type} [FiniteStream ρ Char] {s t : ρ}
    {n m : Nat} (h : f.runN s n = some (t, m)) : n < m :=
  have hs := f.steps s n h
  Nat.lt_of_le_of_ne hs.le fun e => Nat.lt_irrefl (toList s).length <|
    Eq.subst (motive := fun x => (toList x).length < (toList s).length)
      (hs.eq.trans (congrArg (drop s) (Eq.subst (motive := (· - n = 0)) e n.sub_self)))
      (f.shorter hn h)

/-- `sat p` reads one character. -/
theorem count_runN {p : Char → Prop} [DecidablePred p] [CharClass p] {ρ : Type}
    [FiniteStream ρ Char]
    {s t : ρ} {n m : Nat} : (sat p).runN s n = some (t, m) → m = n + 1 :=
  show (match next? s with | some (c, t) => if p c then some (t, n + 1) else none | none => none) =
      some (t, m) → m = n + 1 from
  match next? s with
  | some (c, _) => if hc : p c then fun h =>
      (congrArg Prod.snd (Option.some.inj ((ite_eq_left hc).symm.trans h))).symm
    else fun h => nomatch (ite_eq_right hc).symm.trans h
  | none => nofun

/-- `longest f (sat p)` where `f` has no empty word: one character of `p` only when `f` finds
nothing, since any match of `f` is at least as long. Runs `sat p` only then. -/
@[inline] def orFallback (f : Lexer L₁) (p : Char → Prop) [DecidablePred p] [CharClass p]
    (hn : f.nullable = false := by decide) : Lexer fun w => L₁ w ∨ Single p w :=
  (f.longest (sat p)).refineRunN (fun s n => f.runN s n <|> (sat p).runN s n)
    fun s n => show (f.runN s n <|> (sat p).runN s n) =
        pickLonger (f.runN s n) ((sat p).runN s n) from
      match hf : f.runN s n with
      | none => rfl
      | some (_, m) => match hs : (sat p).runN s n with
        | none => rfl
        | some _ => (ite_eq_left (Eq.subst (motive := (· ≤ m)) (count_runN hs).symm
            (f.lt_runN hn hf))).symm

/-- The longest of the words `ws`, as in a "one of" rule, read with their trie `t`: pass a
top-level constant for `t`, so the trie is built once. -/
@[inline] def oneOf (ws : List (List Char)) (t : Trie := .ofList ws)
    (ht : t = .ofList ws := by rfl) : Lexer (· ∈ ws) where
  runN := Trie.runN t
  munch s n := Eq.subst (motive := fun P => MaxMunch P _ _)
    (funext fun w => propext (Eq.subst (motive := fun t' => t'.contains w = true ↔ w ∈ ws)
      ht.symm (Trie.contains_ofList ws w)))
    (Trie.munch_runN _ s n)
  steps s n := fun {_ _} h => Trie.steps_runN _ s n h
  nullable := ws.contains []
  first := ws.filterMap fun w => w.head?.map fun c => (c, c)
  follow := ws.flatten.map fun c => (c, c)
  nullable_ok h := List.elem_iff.mpr h
  first_ok h := ⟨_, List.mem_filterMap.mpr ⟨_, h, rfl⟩, Char.le_refl _, Char.le_refl _⟩
  follow_ok w _ x _ h :=
    ⟨_, List.mem_map_of_mem (List.mem_flatten_of_mem h (List.mem_append_right w (.head x))),
      Char.le_refl _, Char.le_refl _⟩

/-! ### Lexemes and decisions -/

variable {ρ : Type} [FiniteStream ρ Char]

/-- The lexeme that a run `o` of `f` at `origin` gives, if it found one. -/
@[inline] def lexemeOf (f : Lexer L) (origin : ρ) :
    (o : Option (ρ × Nat)) → f.runN origin 0 = o → Option (Lexeme L origin)
  | some (t, m), h =>
    have hs := f.steps origin 0 h
    some ⟨⟨t, m, hs.sub_le, hs.drop_eq, hs.eq⟩,
      Eq.subst (motive := fun o => MaxMunch L _ (o.map fun p => toList p.1)) h (f.munch origin 0)⟩
  | none, _ => none

/-- The lexeme of `L` at `origin`, if there is one: its position is built once, from the stream
and count that `runN` returns. -/
@[inline] def lexeme? (f : Lexer L) (origin : ρ) : Option (Lexeme L origin) :=
  f.lexemeOf origin _ rfl

/-- Any run of `f` at `origin` gives the lexeme `lexeme?` does. -/
theorem lexemeOf_eq (f : Lexer L) (origin : ρ) : ∀ o h, f.lexemeOf origin o h = f.lexeme? origin
  | _, rfl => rfl

theorem lexemeOf_eq_none (f : Lexer L) (origin : ρ) :
    ∀ o h, f.lexemeOf origin o h = none → MaxMunch L (toList origin) none
  | none, h, _ =>
    Eq.subst (motive := fun o => MaxMunch L _ (o.map fun p => toList p.1)) h (f.munch origin 0)

/-- `lexeme?` finds nothing only when no prefix at `origin` is a word of `L`. -/
theorem lexeme?_eq_none (f : Lexer L) (origin : ρ) (h : f.lexeme? origin = none) :
    MaxMunch L (toList origin) none :=
  f.lexemeOf_eq_none origin _ rfl h

/-- The lexeme of a lexer whose language has the empty word: there always is one. -/
@[inline] def lexemeOfEmpty (f : Lexer L) (h : L []) (origin : ρ) : Lexeme L origin :=
  match e : f.lexeme? origin with
  | some t => t
  | none => ((f.lexeme?_eq_none origin e).max_none h rfl).elim

/-- **Longest match.** If the first `k` characters at `origin` are a word of `L`, `lexeme?` returns
a lexeme, and by `Lexeme.le_offset` it covers at least those `k` characters. -/
theorem lexeme?_longest (f : Lexer L) (origin : ρ) {k : Nat} (hk : k ≤ (toList origin).length)
    (h : L ((toList origin).take k)) : ∃ t ∈ f.lexeme? origin, k ≤ t.offset :=
  match ht : f.lexeme? origin with
  | some t => ⟨t, rfl, t.le_offset hk h⟩
  | none => ((f.lexeme?_eq_none origin ht).max_none h (List.take_append_drop k _).symm).elim

/-- Whether all of `s` is a word of `L`. -/
@[inline] def accepts (f : Lexer L) (s : ρ) : Bool :=
  match f.runN s 0 with | some (t, _) => (next? t).isNone | none => false

theorem accepts_iff (f : Lexer L) (s : ρ) : f.accepts s ↔ L (toList s) :=
  show (match f.runN s 0 with | some (t, _) => (next? t).isNone | none => false) = true ↔ _ from
  match f.runN s 0, f.munch s 0 with
  | some _, m => ⟨fun hn => m.sound_some.elim fun p ⟨hp, e⟩ =>
      Eq.subst (motive := L) (e.trans <| (congrArg (p ++ ·)
        (next?_eq_none.mp (Option.isNone_iff_eq_none.mp hn))).trans (List.append_nil p)).symm hp,
    fun hp => Option.isNone_iff_eq_none.mpr <| next?_eq_none.mpr <|
      List.suffix_nil.mp (m.max_some hp (List.append_nil _).symm)⟩
  | none, m => ⟨nofun, fun hp => (m.max_none hp (List.append_nil _).symm).elim⟩

end Lexer

end FiniteStream
