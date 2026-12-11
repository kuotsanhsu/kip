module

public import C17.Impl.FiniteStream
public import C17.Theory.Splice

@[expose] public section

/-! # The splice stream: see `C17.Spec.Splice` -/

open FiniteStream

/-- A stream with its splices deleted. -/
structure Splices (ρ : Type) where
  inner : ρ

namespace Splices

open FiniteStream

variable {ρ : Type} [FiniteStream ρ Char]

theorem toList_of_next? {s t : ρ} {c : Char} (h : Std.Stream.next? s = some (c, t)) :
    toList s = c :: toList t := by
  rw [toList_eq s, h]

/-- What follows a backslash, given the stream `t` just past it: rare, so not inlined. -/
@[specialize] def backslash (t : ρ) : Option (Char × Splices ρ) :=
  match _h : Std.Stream.next? t with
  | some (d, u) =>
    if d = '\n' then
      match _h' : Std.Stream.next? u with
      | none => none
      | some (c, v) => if c = '\\' then backslash v else some (c, ⟨v⟩)
    else some ('\\', ⟨t⟩)
  | none => some ('\\', ⟨t⟩)
termination_by (toList t).length
decreasing_by
  have := length_lt _h; have := length_lt _h'; omega

/-- The next character: one comparison, unless it is a backslash. -/
@[inline] def next? (s : Splices ρ) : Option (Char × Splices ρ) :=
  match Std.Stream.next? s.inner with
  | none => none
  | some (c, t) => if c = '\\' then backslash t else some (c, ⟨t⟩)

theorem backslash_eq (t : ρ) :
    (backslash t).rec [] (fun (c, w) => c :: splices (toList w.inner)) =
      splices ('\\' :: toList t) := by
  fun_induction backslash with
  | case1 t u hu h =>
    simp [toList_of_next? h, next?_eq_none.mp hu, splices]
  | case2 t u v h hu ih =>
    rw [ih, toList_of_next? h, toList_of_next? hu]; simp [splices]
  | case3 t u c v hu hc h =>
    simp [toList_of_next? h, toList_of_next? hu, splices, splices_of_ne hc]
  | case4 t d u h hd =>
    simp [toList_of_next? h, splices_bs_of_ne hd]
  | case5 t h =>
    simp [next?_eq_none.mp h, splices_bs_nil]

instance : FiniteStream (Splices ρ) Char where
  next?
  toList s := splices (toList s.inner)
  toList_eq s := by
    show splices _ = (next? s).rec [] fun (c, t) => c :: splices (toList t.inner)
    unfold next?
    have hs := toList_eq s.inner
    cases h₁ : Std.Stream.next? s.inner with
    | none => simp [next?_eq_none.mp h₁]
    | some p =>
      obtain ⟨c, t⟩ := p
      rw [h₁] at hs; simp only at hs
      simp only [hs]
      by_cases hc : c = '\\'
      · subst hc
        simp only [↓reduceIte]
        exact (backslash_eq t).symm
      · simp only [hc, ↓reduceIte]
        exact splices_of_ne hc

end Splices
