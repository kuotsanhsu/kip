module

public import C17.Spec.Trigraph

@[expose] public section

/-! # Equations of `trigraphs` -/

@[simp]
theorem trigraphs_nil : trigraphs [] = [] := trigraphs.eq_3

variable {c : Char} {w : List Char}

theorem trigraphs_qq_of_none (h : trigraph? c = none) :
    trigraphs ('?' :: '?' :: c :: w) = '?' :: trigraphs ('?' :: c :: w) := by
  simp [trigraphs, h]

theorem trigraphs_of_ne (h : c ≠ '?') : trigraphs (c :: w) = c :: trigraphs w :=
  trigraphs.eq_2 c w fun _ _ e _ => h e

theorem trigraphs_q_of_ne (h : c ≠ '?') :
    trigraphs ('?' :: c :: w) = '?' :: trigraphs (c :: w) :=
  trigraphs.eq_2 '?' (c :: w) fun _ _ _ e => h (List.cons.inj e).1
