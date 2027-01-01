module

public import C17.Spec.Splice
public import C17.Spec.Trigraph

/-! # Equations of `trigraphs` -/

@[simp]
public
theorem trigraphs_nil : trigraphs [] = [] := trigraphs.eq_3

variable {c : Char} {w : List Char}

public
theorem trigraphs_qq_of_some {d} (h : trigraph? c = some d) :
    trigraphs ('?' :: '?' :: c :: w) = d :: trigraphs w :=
  (trigraphs.eq_1 c w).trans (h ▸ rfl)

public
theorem trigraphs_qq_of_none (h : trigraph? c = none) :
    trigraphs ('?' :: '?' :: c :: w) = '?' :: trigraphs ('?' :: c :: w) :=
  (trigraphs.eq_1 c w).trans (h ▸ rfl)

public
theorem trigraphs_of_ne (h : c ≠ '?') : trigraphs (c :: w) = c :: trigraphs w :=
  trigraphs.eq_2 c w fun _ _ e _ => h e

public
theorem trigraphs_q_of_ne (h : c ≠ '?') : trigraphs ('?' :: c :: w) = '?' :: trigraphs (c :: w) :=
  trigraphs.eq_2 '?' (c :: w) fun _ _ _ e => h (List.cons.inj e).left

/-! # Equations of `splices` -/

@[simp]
public
theorem splices_nil : splices [] = [] := splices.eq_3

public
theorem splices_of_ne {c : Char} {w : List Char} (h : c ≠ '\\') :
    splices (c :: w) = c :: splices w :=
  splices.eq_2 c w fun _ e _ => h e

public
theorem splices_bs_of_ne {d : Char} {w : List Char} (h : d ≠ '\n') :
    splices ('\\' :: d :: w) = '\\' :: splices (d :: w) :=
  splices.eq_2 '\\' (d :: w) fun _ _ e => h (List.cons.inj e).left
