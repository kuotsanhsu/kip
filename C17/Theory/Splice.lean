module

public import C17.Spec.Splice

@[expose] public section

/-! # Equations of `splices` -/

@[simp] theorem splices_nil : splices [] = [] := by rw [splices]

theorem splices_of_ne {c : Char} {w : List Char} (h : c ≠ '\\') :
    splices (c :: w) = c :: splices w :=
  match c, w with
  | '\\', _ => absurd rfl h
  | _, [] => by rw [splices]; simp_all
  | _, _ :: _ => by rw [splices]; simp_all

theorem splices_bs_of_ne {d : Char} {w : List Char} (h : d ≠ '\n') :
    splices ('\\' :: d :: w) = '\\' :: splices (d :: w) := by
  rw [splices]; simp_all

theorem splices_bs_nil : splices ['\\'] = ['\\'] := by simp [splices]
