module

public import C17.Impl.FiniteStream
public import C17.Spec.Trigraph

@[expose] public section

/-! # The trigraph stream: see `C17.Spec.Trigraph` -/

open FiniteStream

/-- A stream with its trigraph sequences replaced. -/
structure Trigraphs (ρ : Type) where
  inner : ρ

namespace Trigraphs

variable {ρ : Type} [FiniteStream ρ Char]

/-- The next character: a `?` looks two characters ahead. -/
@[inline]
def next? (s : Trigraphs ρ) : Option (Char × Trigraphs ρ) :=
  match FiniteStream.next? s.inner with
  | none => none
  | some (c, t) =>
    if c = '?' then
      match FiniteStream.next? t with
      | none => some ('?', ⟨t⟩)
      | some (d, u) =>
        if d = '?' then
          match FiniteStream.next? u with
          | none => some ('?', ⟨t⟩)
          | some (e, v) =>
            match trigraph? e with
            | some f => some (f, ⟨v⟩)
            | none => some ('?', ⟨t⟩)
        else some ('?', ⟨t⟩)
    else some (c, ⟨t⟩)

@[simp]
theorem trigraphs_nil : trigraphs [] = [] := by rw [trigraphs]

variable {c : Char} {w : List Char}

theorem trigraphs_qq_of_none (h : trigraph? c = none) :
    trigraphs ('?' :: '?' :: c :: w) = '?' :: trigraphs ('?' :: c :: w) := by
  rw [trigraphs, h]

theorem trigraphs_of_ne (h : c ≠ '?') : trigraphs (c :: w) = c :: trigraphs w :=
  match c, w with
  | '?', _ => absurd rfl h
  | c, [] => by rw [trigraphs]; simp_all
  | c, [_] => by rw [trigraphs]; simp_all
  | c, _ :: _ :: _ => by rw [trigraphs]; simp_all

theorem trigraphs_q_of_ne (h : c ≠ '?') :
    trigraphs ('?' :: c :: w) = '?' :: trigraphs (c :: w) := by
  match c, w with
  | '?', _ => exact absurd rfl h
  | d, w => rw [trigraphs]; simp_all

instance : FiniteStream (Trigraphs ρ) Char where
  next?
  toList s := trigraphs (toList s.inner)
  toList_eq s := by
    show trigraphs _ = (next? s).rec [] fun (c, t) => c :: trigraphs (toList t.inner)
    unfold next?
    have hs := toList_eq s.inner
    cases h₁ : Std.Stream.next? s.inner with
    | none => rw [h₁] at hs; simp [hs]
    | some p =>
      obtain ⟨c, t⟩ := p
      rw [h₁] at hs; simp only at hs
      simp only [hs]
      by_cases hc : c = '?'
      · subst hc
        simp only [↓reduceIte]
        have ht := toList_eq t
        cases h₂ : Std.Stream.next? t with
        | none => rw [h₂] at ht; simp [ht, trigraphs]
        | some p =>
          obtain ⟨d, u⟩ := p
          rw [h₂] at ht; simp only at ht
          simp only [ht]
          by_cases hd : d = '?'
          · subst hd
            simp only [↓reduceIte]
            have hu := toList_eq u
            cases h₃ : Std.Stream.next? u with
            | none => simp [next?_eq_none.mp h₃, ht, trigraphs]
            | some p =>
              obtain ⟨e, v⟩ := p
              rw [h₃] at hu; simp only at hu
              simp only [hu]
              cases h : trigraph? e with
              | some f => simp [trigraphs, h]
              | none => simp only [trigraphs_qq_of_none h, ht, hu]
          · simp only [hd, ↓reduceIte, ht]
            exact trigraphs_q_of_ne hd
      · simp only [hc, ↓reduceIte]
        exact trigraphs_of_ne hc

end Trigraphs
