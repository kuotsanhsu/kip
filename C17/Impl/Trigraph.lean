module

public import C17.Impl.FiniteStream
public import C17.Theory.Trigraph

@[expose] public section

/-! # The trigraph stream: see `C17.Spec.Trigraph` -/

namespace FiniteStream

/-- A stream with its trigraph sequences replaced. -/
structure Trigraphs (ρ : Type) where
  inner : ρ

namespace Trigraphs

variable {ρ : Type} [FiniteStream ρ Char]

/-- What a `?` reads as, given the stream `t` just past it: a trigraph's character, or `?` itself.
It looks two characters ahead. -/
@[inline] def question (t : ρ) : Char × Trigraphs ρ :=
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
@[specialize] def questionChar (t : ρ) : Char := (question t).1

/-- The stream after `question`: see `questionChar`. -/
@[specialize] def questionRest (t : ρ) : Trigraphs ρ := (question t).2

/-- The next character: one comparison, unless it is a `?`. -/
@[inline]
def next? (s : Trigraphs ρ) : Option (Char × Trigraphs ρ) :=
  match FiniteStream.next? s.inner with
  | none => none
  | some (c, t) => if c = '?' then some (questionChar t, questionRest t) else some (c, ⟨t⟩)

theorem next?_of_none {s : Trigraphs ρ} (h : FiniteStream.next? s.inner = none) :
    s.next? = none := by
  simp [next?, h]

/-- A character other than `?` is read as it is. -/
theorem next?_of_ne {s : Trigraphs ρ} {c : Char} {t : ρ}
    (h : FiniteStream.next? s.inner = some (c, t)) (hc : c ≠ '?') : s.next? = some (c, ⟨t⟩) := by
  simp [next?, h, hc]

instance : FiniteStream (Trigraphs ρ) Char where
  next?
  toList s := trigraphs (toList s.inner)
  toList_eq s := match h₁ : FiniteStream.next? s.inner with
    | none => by simp [next?, questionChar, questionRest, question, h₁, next?_eq_none.mp h₁]
    | some (c, t) =>
      if hc : c = '?' then match h₂ : FiniteStream.next? t with
        | none => by
          simp [next?, questionChar, questionRest, question, h₁, hc, h₂, toList_of_next? h₁, next?_eq_none.mp h₂, trigraphs]
        | some (d, u) =>
          if hd : d = '?' then match h₃ : FiniteStream.next? u with
            | none => by simp [next?, questionChar, questionRest, question, h₁, hc, h₂, hd, h₃, toList_of_next? h₁, toList_of_next? h₂,
                next?_eq_none.mp h₃, trigraphs]
            | some (e, v) => match h : trigraph? e with
              | some _ => by simp [next?, questionChar, questionRest, question, h₁, hc, h₂, hd, h₃, h, toList_of_next? h₁,
                  toList_of_next? h₂, toList_of_next? h₃, trigraphs]
              | none => by simp [next?, questionChar, questionRest, question, h₁, hc, h₂, hd, h₃, h, toList_of_next? h₁,
                  toList_of_next? h₂, toList_of_next? h₃, trigraphs_qq_of_none h]
          else by simp [next?, questionChar, questionRest, question, h₁, hc, h₂, hd, toList_of_next? h₁, toList_of_next? h₂,
            trigraphs_q_of_ne hd]
      else by simp [next?, questionChar, questionRest, question, h₁, hc, toList_of_next? h₁, trigraphs_of_ne hc]

end Trigraphs

end FiniteStream
