module

public import C17.Impl.FiniteStream
public import C17.Spec.Trigraph
import C17.Theory.Phases

/-! # The trigraph stream: see `C17.Spec.Trigraph` -/

namespace FiniteStream

/-- A stream with its trigraph sequences replaced. -/
public
structure Trigraphs (ρ : Type) where
  inner : ρ

namespace Trigraphs

variable {ρ : Type} [FiniteStream ρ Char]

/-- What a `?` reads as, given the stream `t` just past it: a trigraph's character, or `?` itself.
It looks two characters ahead. -/
@[inline]
def question (t : ρ) : Char × Trigraphs ρ :=
  match FiniteStream.next? t with
  | none => ('?', ⟨t⟩)
  | some (d, u) =>
    if d = '?' then
      match FiniteStream.next? u with
      | none => ('?', ⟨t⟩)
      | some (e, v) =>
        match trigraph? e with
        | some f => (f, ⟨v⟩)
        | none => ('?', ⟨t⟩)
    else ('?', ⟨t⟩)

/-- The character of `question`. `question` is cut in two halves that are not inlined: every lexer
reads its characters through `next?`, and a copy of the lookahead in each of those reads made most
of the code compiled for the verified lexers; each half returns a scalar, so neither allocates. -/
@[specialize]
def questionChar (t : ρ) : Char := (question t).fst

/-- The stream after `question`: see `questionChar`. -/
@[specialize]
def questionRest (t : ρ) : Trigraphs ρ := (question t).snd

/-- The next character: one comparison, unless it is a `?`. -/
@[inline]
public
def next? (s : Trigraphs ρ) : Option (Char × Trigraphs ρ) :=
  match FiniteStream.next? s.inner with
  | none => none
  | some (c, t) => if c = '?' then some (questionChar t, questionRest t) else some (c, ⟨t⟩)

public
theorem next?_of_none {s : Trigraphs ρ} (h : FiniteStream.next? s.inner = none) :
    s.next? = none := by
  simp [next?, h]

/-- A character other than `?` is read as it is. -/
public
theorem next?_of_ne {s : Trigraphs ρ} {c : Char} {t : ρ}
    (h : FiniteStream.next? s.inner = some (c, t)) (hc : c ≠ '?') : s.next? = some (c, ⟨t⟩) := by
  simp [next?, h, hc]

/-- A `?` is read by `question`. -/
theorem next?_of_question {s : Trigraphs ρ} {t : ρ} (h : FiniteStream.next? s.inner = some ('?', t)) :
    s.next? = some (questionChar t, questionRest t) := by
  simp [next?, h]

/-- `question` reads what trigraph replacement makes of a `?` and the characters after it. -/
theorem question_eq (t : ρ) :
    trigraphs ('?' :: toList t) = questionChar t :: trigraphs (toList (questionRest t).inner) :=
  question.fun_cases_unfolding t (fun q => trigraphs ('?' :: toList t) = q.fst :: trigraphs (toList q.snd.inner))
    (fun h => next?_eq_none.mp h ▸ trigraphs.eq_2 '?' [] nofun)
    (fun _ hv ht => (toList_of_next? ht).trans (congrArg _ (next?_eq_none.mp hv)) ▸
      trigraphs.eq_2 '?' ['?'] fun _ _ _ e => nomatch (List.cons.inj e).right)
    (fun _ _ _ hv _ h ht => (toList_of_next? ht).trans (congrArg _ (toList_of_next? hv)) ▸ trigraphs_qq_of_some h)
    (fun _ _ _ hv h ht => (toList_of_next? ht).trans (congrArg _ (toList_of_next? hv)) ▸ trigraphs_qq_of_none h)
    (fun _ _ ht hd => toList_of_next? ht ▸ trigraphs_q_of_ne hd)

public
instance : FiniteStream (Trigraphs ρ) Char where
  next?
  toList s := trigraphs (toList s.inner)
  toList_eq s := match h₁ : FiniteStream.next? s.inner with
    | none => by simp [next?_of_none h₁, next?_eq_none.mp h₁]
    | some (c, t) =>
      if hc : c = '?' then by simp [next?_of_question (hc ▸ h₁), toList_of_next? h₁, hc, question_eq]
      else by simp [next?_of_ne h₁ hc, toList_of_next? h₁, trigraphs_of_ne hc]

end Trigraphs

end FiniteStream
