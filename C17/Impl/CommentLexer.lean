module

public import C17.Spec.Comment
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

@[expose] public section

/-! # Lexing comments (6.4.9) and white space

A block comment is read to the first `*/` (§6.4.9p1), a line comment to the next new-line
(§6.4.9p2), white space as far as it goes. Each lexer carries its proof of longest match against
the languages of `C17.Spec.Comment`. -/

open FiniteStream Lexer

/-- What a line comment holds: anything but a new-line. -/
def NotNewLine (c : Char) : Prop := c ≠ '\n'
/-- Any character, to read to the end. -/
def AnyChar (_ : Char) : Prop := True

instance : DecidablePred NotNewLine := fun _ => inferInstanceAs (Decidable (¬_))
instance : DecidablePred AnyChar := fun _ => inferInstanceAs (Decidable True)

instance : CharClass NotNewLine where
  ranges := [('\x00', '\t'), ('\x0B', CharSet.maxChar)]
  mem c h := by unfold NotNewLine at h; char_ranges c
instance : CharClass AnyChar where
  ranges := CharSet.univ
  mem c _ := CharSet.mem_univ c

namespace Comment

/-! ## Block comments -/

/-- What follows the first `*/` in `l`, if there is one. -/
def afterClose : List Char → Option (List Char)
  | '*' :: '/' :: l => some l
  | _ :: l => afterClose l
  | [] => none

theorem afterClose_cons {c l} (h : ¬(c = '*' ∧ l.head? = some '/')) :
    afterClose (c :: l) = afterClose l := by
  cases l with
  | nil => simp [afterClose]
  | cons d l =>
    rw [afterClose]; intro _ hc hd; exact h ⟨hc, congrArg some (List.cons.inj hd).1⟩

theorem afterClose_some :
    ∀ {l r}, afterClose l = some r → ∃ s, l = s ++ '*' :: '/' :: r ∧ ¬['*', '/'] <:+: s
  | [], _, h => nomatch h
  | c :: l, r, h =>
    if hc : c = '*' ∧ l.head? = some '/' then
      match c, l, hc, h with
      | _, d :: _, ⟨rfl, hl⟩, h =>
        match d, Option.some.inj hl, h with
        | _, rfl, h => ⟨[], Eq.subst (motive := fun u => '*' :: '/' :: _ = '*' :: '/' :: u)
            (Option.some.inj h) rfl, by simp⟩
    else
      match afterClose_some (Eq.subst (motive := (· = some r)) (afterClose_cons hc) h) with
      | ⟨s, e, hs⟩ => ⟨c :: s, congrArg (c :: ·) e, fun hi =>
          (List.infix_cons_iff.mp hi).elim (fun hp => match s, hp with
            | d :: _, hp => by simp at hp; exact hc ⟨hp.1.symm, by simp [e, hp.2.symm]⟩
            | [], hp => by simp at hp) hs⟩

theorem afterClose_of :
    ∀ {s r}, ¬['*', '/'] <:+: s → afterClose (s ++ '*' :: '/' :: r) = some r
  | [], _, _ => rfl
  | c :: s, r, h =>
    have hs : ¬['*', '/'] <:+: s := fun hi => h (hi.trans (List.suffix_cons c s).isInfix)
    (afterClose_cons fun ⟨hc, hd⟩ => by
      subst hc; cases s with
      | nil => simp at hd
      | cons d s => exact h (List.infix_cons_iff.mpr (.inl (by simp_all)))).trans
      (afterClose_of hs)

theorem afterClose_isSome {l} : ['*', '/'] <:+: l → (afterClose l).isSome
  | ⟨s, t, e⟩ => Eq.subst (motive := fun u => (afterClose u).isSome = true) e (go t s)
where
  go (t : List Char) : ∀ s, (afterClose (s ++ ['*', '/'] ++ t)).isSome
    | [] => rfl
    | c :: s =>
      if hc : c = '*' ∧ (s ++ ['*', '/'] ++ t).head? = some '/' then
        match c, s, hc with
        | _, [], ⟨rfl, _⟩ => rfl
        | _, d :: _, ⟨rfl, hl⟩ => match d, Option.some.inj hl with | _, rfl => rfl
      else Eq.subst (motive := (Option.isSome · = true)) (afterClose_cons hc).symm (go t s)

/-- The words of `BlockComment` at `/* l` are those that stop at the first `*/`. -/
theorem munch_afterClose (l : List Char) :
    MaxMunch BlockComment ('/' :: '*' :: l) (afterClose l) where
  sound r h := match afterClose_some h with | ⟨s, e, hs⟩ => ⟨_, ⟨s, rfl, hs⟩, by simp [e]⟩
  max
    | _, r, ⟨s, rfl, hs⟩, e =>
      ⟨r, Eq.subst (motive := fun u => afterClose u = some r)
        (by simpa using e : l = s ++ '*' :: '/' :: r).symm (afterClose_of hs), List.suffix_refl r⟩

/-- If no block comment starts `/*` followed by `l`, it is a partial comment. -/
theorem partial_of_none {l} (h : MaxMunch BlockComment ('/' :: '*' :: l) none) :
    PartialComment ('/' :: '*' :: l) :=
  ⟨l, rfl, fun hi => match e : afterClose l, afterClose_isSome hi with
    | some r, _ => match (munch_afterClose l).sound r e with | ⟨_, hp, ep⟩ => h.max_none hp ep⟩

variable {ρ : Type} [FiniteStream ρ Char]

/-- Read up to the first `*/`, where `star` says whether the last character read was `*`. -/
@[specialize] def close (star : Bool) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => none
  | some (c, t) => if star && c == '/' then some (t, n + 1) else close (c == '*') t (n + 1)
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

theorem close_eq (star : Bool) (s : ρ) (n : Nat) :
    (close star s n).map (fun p => toList p.1) =
      afterClose ((if star then ['*'] else []) ++ toList s) := by
  rw [close]; split
  · next h => rw [next?_eq_none.mp h]; cases star <;> rfl
  · next c t h =>
    rw [(toList_eq s).trans (h.symm.rec rfl)]; split
    · next hc => obtain ⟨rfl, hc⟩ := Bool.and_eq_true_iff.mp hc; simp_all [afterClose]
    · next hc =>
      rw [close_eq (c == '*') t (n + 1)]; cases star <;> by_cases hc' : c = '*' <;>
        simp_all [afterClose_cons]
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

theorem steps_close (star : Bool) (s : ρ) (n : Nat) {u m} (h : close star s n = some (u, m)) :
    StepRel s n u m := by
  unfold close at h; split at h
  · cases h
  · next c t hn =>
    split at h
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h; exact StepRel.step hn n
    · exact (StepRel.step hn n).trans (steps_close (c == '*') t (n + 1) h)
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

/-- A block comment, from the start. -/
@[specialize] def blockRun (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  match next? s with
  | some ('/', t) => match next? t with
    | some ('*', u) => close false u (n + 2)
    | _ => none
  | _ => none

theorem munch_blockRun (s : ρ) (n : Nat) :
    MaxMunch BlockComment (toList s) ((blockRun s n).map fun p => toList p.1) := by
  have none : ∀ {l}, (∀ u, l ≠ '/' :: '*' :: u) → MaxMunch BlockComment l none :=
    fun h => ⟨nofun, fun | _, _, ⟨_, rfl, _⟩, e => (h _ e).elim⟩
  unfold blockRun; split
  · next t h =>
    have e : toList s = '/' :: toList t := (toList_eq s).trans (h.symm.rec rfl)
    rw [e]; split
    · next u h' =>
      have e' : toList t = '*' :: toList u := (toList_eq t).trans (h'.symm.rec rfl)
      rw [e', close_eq false u (n + 2)]; exact munch_afterClose _
    · next h' =>
      exact none fun _ e => match next?_eq_some (List.cons.inj e).2 with | ⟨u', hu, _⟩ => h' u' hu
  · next h => exact none fun _ e => match next?_eq_some e with | ⟨t, ht, _⟩ => h t ht

theorem steps_blockRun (s : ρ) (n : Nat) {v m} (h : blockRun s n = some (v, m)) :
    StepRel s n v m := by
  unfold blockRun at h; split at h
  · next t h1 =>
    split at h
    · next u h2 =>
      exact ((StepRel.step h1 n).trans (StepRel.step h2 (n + 1))).trans
        (steps_close false u (n + 2) h)
    · cases h
  · cases h

/-- A block comment. -/
@[inline] def blockComment : Lexer BlockComment where
  runN := blockRun
  munch := munch_blockRun
  steps := steps_blockRun
  nullable := false
  first := [('/', '/')]
  follow := []
  nullable_ok := nofun
  first_ok
    | ⟨_, e, _⟩ => Eq.subst (motive := CharSet.Mem [('/', '/')]) (List.cons.inj e).1.symm
        ⟨_, .head [], Char.le_refl _, Char.le_refl _⟩
  follow_ok
    | _, c, x, ⟨s, rfl, hs⟩, ⟨s', e, hs'⟩ =>
      have e' : s ++ '*' :: '/' :: c :: x = s' ++ '*' :: '/' :: [] := by simpa using e
      nomatch (afterClose_of (r := c :: x) hs).symm.trans
        (Eq.subst (motive := fun u => afterClose u = some []) e'.symm (afterClose_of hs'))

/-! ## Line comments and white space -/

/-- A line comment. -/
@[inline] def lineComment : Lexer LineComment :=
  ((eq '/').seq ((eq '/').seq (star NotNewLine))).subst fun w =>
    { mp h := match w, h with
        | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩ => ⟨s, rfl, hs⟩
      mpr h := match w, h with
        | _, ⟨s, rfl, hs⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩ }

/-- White space, as much as there is. -/
@[inline] def whiteSpaces : Lexer WhiteSpaces := star WhiteSpace

/-- Everything to the end. -/
@[inline] def rest : Lexer fun w => ∀ c ∈ w, AnyChar c := star AnyChar

end Comment
