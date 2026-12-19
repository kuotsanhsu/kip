module

public import C17.Spec.Splice

@[expose] public section

/-! # Equations of `splices` -/

@[simp]
theorem splices_nil : splices [] = [] := splices.eq_3

theorem splices_of_ne {c : Char} {w : List Char} (h : c ≠ '\\') :
    splices (c :: w) = c :: splices w :=
  splices.eq_2 c w fun _ e _ => h e

theorem splices_bs_of_ne {d : Char} {w : List Char} (h : d ≠ '\n') :
    splices ('\\' :: d :: w) = '\\' :: splices (d :: w) :=
  splices.eq_2 '\\' (d :: w) fun _ _ e => h (List.cons.inj e).1

theorem splices_bs_nil : splices ['\\'] = ['\\'] := rfl
