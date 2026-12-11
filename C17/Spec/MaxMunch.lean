module

public import C17.Spec.Grammar

@[expose] public section

/-! # Longest match -/

/-- §6.4p4  *longest match*:
the next preprocessing token is the longest sequence of characters that could constitute a
preprocessing token.

`MaxMunch L l o`: `o` is what is left of `l` after its longest prefix in `L`, or `none` if no
prefix of `l` is in `L`.
-/
structure MaxMunch {γ} (L : List γ → Prop) (l : List γ) (o : Option (List γ)) : Prop where
  /-- What is left follows a word of `L`. -/
  sound : ∀ r ∈ o, ∃ p, L p ∧ l = p ++ r
  /-- Any word of `L` that `l` starts with leaves at least as much: `o` is no longer than its
  rest. -/
  max : ∀ p r, L p → l = p ++ r → ∃ r' ∈ o, r' <:+ r
