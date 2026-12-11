module

public import C17.Spec.IntegerConstant
public import C17.Theory.Grammar

@[expose] public section

/-! # Facts about integer constants

Each left-recursive rule of §6.4.4.1p1 (*decimal-constant digit*, …) holds exactly of its first
characters and then a run of digits. -/

theorem DecimalConstant.iff_run {n} : DecimalConstant n ↔
    ∃ a bs, n = a :: bs ∧ NonzeroDigit a ∧ ∀ b ∈ bs, Digit b where
  mp h := h.rec (⟨·, [], rfl, ·, nofun⟩) fun
    | _, d, _, hd, ⟨a, bs, rfl, ha, hbs⟩ => ⟨a, bs ++ [d], rfl, ha,
      List.forall_mem_append.mpr ⟨hbs, List.forall_mem_singleton.mpr hd⟩⟩
  mpr h := match n, h with
    | _, ⟨a, _, rfl, ha, hbs⟩ => (Star.single_iff.mpr hbs).foldl
      (fun | _, _, hs, ⟨_, hd, rfl⟩ => .tail _ _ hs hd) (nonzero a ha)

theorem OctalConstant.iff_run {n} : OctalConstant n ↔
    ∃ bs, n = '0' :: bs ∧ ∀ b ∈ bs, OctalDigit b where
  mp h := h.rec ⟨[], rfl, nofun⟩ fun
    | _, d, _, hd, ⟨bs, rfl, hbs⟩ =>
      ⟨bs ++ [d], rfl, List.forall_mem_append.mpr ⟨hbs, List.forall_mem_singleton.mpr hd⟩⟩
  mpr h := match n, h with
    | _, ⟨_, rfl, hbs⟩ => (Star.single_iff.mpr hbs).foldl
      (fun | _, _, hs, ⟨_, hd, rfl⟩ => .tail _ _ hs hd) zero

theorem HexadecimalConstant.iff_run {n} : HexadecimalConstant n ↔
    ∃ x a bs, n = '0' :: x :: a :: bs ∧ IsX x ∧ HexadecimalDigit a ∧ ∀ b ∈ bs, HexadecimalDigit b
    where
  mp h := h.rec (⟨·, ·, [], rfl, ·, ·, nofun⟩) fun
    | _, d, _, hd, ⟨x, a, bs, rfl, hx, ha, hbs⟩ => ⟨x, a, bs ++ [d], rfl, hx, ha,
      List.forall_mem_append.mpr ⟨hbs, List.forall_mem_singleton.mpr hd⟩⟩
  mpr h := match n, h with
    | _, ⟨x, a, _, rfl, hx, ha, hbs⟩ => (Star.single_iff.mpr hbs).foldl
      (fun | _, _, hs, ⟨_, hd, rfl⟩ => .tail _ _ hs hd) (head x a hx ha)
