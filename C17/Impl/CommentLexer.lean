module

public import C17.Spec.Comment
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

@[expose] public section

/-! # Lexing comments (6.4.9) and white space -/

open FiniteStream Lexer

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
  match l with
  | [] => rw [afterClose]; simp
  | d :: l => rw [afterClose]; intro _ hc hd; simp_all

theorem afterClose_some : ∀ {l r}, afterClose l = some r →
    ∃ s, l = s ++ '*' :: '/' :: r ∧ ¬['*', '/'] <:+: s
  | c :: l, r, h => by
    by_cases hc : c = '*' ∧ l.head? = some '/'
    · obtain ⟨rfl, hl⟩ := hc
      cases l with
      | nil => simp at hl
      | cons d l =>
        obtain rfl : d = '/' := by simpa using hl
        exact ⟨[], by simp_all [afterClose], by simp⟩
    · rw [afterClose_cons hc] at h
      obtain ⟨s, rfl, hs⟩ := afterClose_some h
      refine ⟨c :: s, rfl, fun hi => ?_⟩
      rcases List.infix_cons_iff.mp hi with hp | hi
      · cases s with
        | nil => simp at hp
        | cons d s => simp at hp hc; exact hc hp.1.symm hp.2.symm
      · exact hs hi
  | [], _, h => nomatch h

theorem afterClose_of : ∀ {s r}, ¬['*', '/'] <:+: s → afterClose (s ++ '*' :: '/' :: r) = some r
  | [], _, _ => rfl
  | c :: s, r, h => by
    have hs : ¬['*', '/'] <:+: s := fun hi => h (hi.trans (List.suffix_cons c s).isInfix)
    rw [List.cons_append, afterClose_cons, afterClose_of hs]
    rintro ⟨rfl, hd⟩
    cases s with
    | nil => simp at hd
    | cons d s => exact h (List.infix_cons_iff.mpr (.inl (by simp_all)))

theorem afterClose_isSome {l} (h : ['*', '/'] <:+: l) : (afterClose l).isSome := by
  obtain ⟨s, t, rfl⟩ := h
  induction s with
  | nil => rfl
  | cons c s ih =>
    by_cases hc : c = '*' ∧ (s ++ ['*', '/'] ++ t).head? = some '/'
    · obtain ⟨rfl, hl⟩ := hc
      cases s with
      | nil => rfl
      | cons d s => obtain rfl : d = '/' := by simpa using hl
                    rfl
    · rw [List.cons_append, List.cons_append, afterClose_cons (by simpa using hc)]; exact ih

/-- The words of `BlockComment` at `/* l` are those that stop at the first `*/`. -/
theorem munch_afterClose (l : List Char) : MaxMunch BlockComment ('/' :: '*' :: l) (afterClose l) where
  sound r h := match afterClose_some h with
    | ⟨s, e, hs⟩ => ⟨_, ⟨s, rfl, hs⟩, by simp [e]⟩
  max
    | _, r, ⟨s, rfl, hs⟩, e => ⟨r, by
        have : l = s ++ '*' :: '/' :: r := by simpa using e
        exact this ▸ afterClose_of hs, List.suffix_refl r⟩

/-- If no block comment starts `/*` followed by `l`, it is a partial comment. -/
theorem partial_of_none {l} (h : MaxMunch BlockComment ('/' :: '*' :: l) none) :
    PartialComment ('/' :: '*' :: l) :=
  ⟨l, rfl, fun hi => match e : afterClose l, afterClose_isSome hi with
    | some r, _ => match (munch_afterClose l).sound r e with
      | ⟨_, hp, ep⟩ => h.max_none hp ep⟩

variable {ρ : Type} [FiniteStream ρ Char]

/-- Read up to the first `*/`, where `star` says whether the last character read was `*`. -/
@[specialize] def close (star : Bool) (s : ρ) : Option ρ :=
  match _h : next? s with
  | none => none
  | some (c, t) => if star && c == '/' then some t else close (c == '*') t
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

theorem close_eq (star : Bool) (s : ρ) :
    (close star s).map toList = afterClose ((if star then ['*'] else []) ++ toList s) := by
  rw [close]
  split
  next h => rw [next?_eq_none.mp h]; cases star <;> rfl
  next c t h =>
    rw [(toList_eq s).trans (h.symm.rec rfl)]
    split
    next hc =>
      obtain ⟨rfl, hc⟩ := Bool.and_eq_true_iff.mp hc
      simp_all [afterClose]
    next hc =>
      rw [close_eq (c == '*') t]
      cases star <;> by_cases hc' : c = '*' <;> simp_all [afterClose_cons]
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

/-- A block comment, from the start. -/
@[specialize] def blockRun (s : ρ) : Option ρ :=
  match next? s with
  | some ('/', t) => match next? t with
    | some ('*', u) => close false u
    | _ => none
  | _ => none

theorem munch_blockRun (s : ρ) : MaxMunch BlockComment (toList s) ((blockRun s).map toList) := by
  have none : ∀ {l}, (∀ u, l ≠ '/' :: '*' :: u) → MaxMunch BlockComment l none :=
    fun h => ⟨nofun, fun | _, _, ⟨_, rfl, _⟩, e => (h _ e).elim⟩
  unfold blockRun
  split
  next t h =>
    have e : toList s = '/' :: toList t := (toList_eq s).trans (h.symm.rec rfl)
    rw [e]
    split
    next u h' =>
      have e' : toList t = '*' :: toList u := (toList_eq t).trans (h'.symm.rec rfl)
      rw [e', close_eq false u]
      exact munch_afterClose _
    next h' =>
      refine none fun u e => ?_
      obtain ⟨u', hu, -⟩ := next?_eq_some (List.cons.inj e).2
      exact h' u' hu
  next h =>
    refine none fun u e => ?_
    obtain ⟨t, ht, -⟩ := next?_eq_some e
    exact h t ht

/-- A block comment. -/
@[inline] def blockComment : Lexer BlockComment where
  run := blockRun
  munch := munch_blockRun
  nullable := false
  first := [('/', '/')]
  follow := []
  nullable_ok := nofun
  first_ok | ⟨_, e, _⟩ => (List.cons.inj e).1 ▸ ⟨_, .head [], Char.le_refl _, Char.le_refl _⟩
  follow_ok
    | _, c, x, ⟨s, rfl, hs⟩, ⟨s', e, hs'⟩ => by
      have e' : s ++ '*' :: '/' :: c :: x = s' ++ '*' :: '/' :: [] := by simpa using e
      have := (afterClose_of (r := c :: x) hs).symm.trans (e' ▸ afterClose_of hs')
      simp at this

/-! ## Line comments and white space -/

/-- A line comment. -/
@[inline] def lineComment : Lexer LineComment :=
  ((eq '/').seq ((eq '/').seq (star NotNewLine))).subst fun w => {
    mp h := match w, h with
      | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩ => ⟨s, rfl, hs⟩
    mpr h := match w, h with
      | _, ⟨s, rfl, hs⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩
  }

/-- White space, as much as there is. -/
@[inline] def whiteSpaces : Lexer WhiteSpaces := star WhiteSpace

/-- Everything to the end. -/
@[inline] def rest : Lexer fun w => ∀ c ∈ w, AnyChar c := star AnyChar

end Comment
