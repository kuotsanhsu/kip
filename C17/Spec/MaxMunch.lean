module

public import C17.Spec.Grammar

@[expose] public section

/-! # Longest match -/

/-- `o` is what is left of `l` after its longest prefix in `L`, or `none` if no prefix of `l` is
in `L`. -/
structure MaxMunch {γ} (L : List γ → Prop) (l : List γ) (o : Option (List γ)) : Prop where
  sound : ∀ r ∈ o, ∃ p, L p ∧ l = p ++ r
  max : ∀ p r, L p → l = p ++ r → ∃ r' ∈ o, r' <:+ r
