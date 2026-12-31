module

public import C17.Spec.IntegerConstant
public import C17.Theory.Grammar

/-! # Facts about integer constants

Each left-recursive rule of §6.4.4.1p1 (*decimal-constant digit*, …) holds exactly of its first
characters and then a run of digits. -/

public
theorem DecimalConstant.iff_run {n} :
    DecimalConstant n ↔ Concat (Single NonzeroDigit) (∀ c ∈ ·, Digit c) n where
  mp h := Concat.run_iff.mp $ h.rec (fun d hd => .base ⟨d, hd, rfl⟩) fun _ d _ hd ih => ih.snoc ⟨d, hd, rfl⟩
  mpr h := Concat.run_iff.mpr h |>.foldl
    (fun | _, ⟨d, hd, e⟩ => e ▸ nonzero d hd)
    (fun | s, _, hs, ⟨d, hd, e⟩ => e ▸ .tail s d hs hd)

public
theorem OctalConstant.iff_run {n} : OctalConstant n ↔ Concat (Single (· = '0')) (∀ c ∈ ·, OctalDigit c) n where
  mp h := Concat.run_iff.mp $ h.rec (.base ⟨'0', rfl, rfl⟩) fun _ d _ hd ih => ih.snoc ⟨d, hd, rfl⟩
  mpr h := Concat.run_iff.mpr h |>.foldl
    (fun | _, ⟨_, rfl, e⟩ => e ▸ zero)
    (fun | s, _, hs, ⟨d, hd, e⟩ => e ▸ .tail s d hs hd)

public
theorem HexadecimalConstant.iff_run {n} : HexadecimalConstant n ↔ Concat (Single (· = '0'))
    (Concat (Single IsX) (Concat (Single HexadecimalDigit) (∀ c ∈ ·, HexadecimalDigit c))) n where
  mp h := h.rec
    (fun x d hx hd =>
      ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, ⟨x, hx, rfl⟩, ⟨_, [], ⟨d, hd, rfl⟩, nofun, rfl⟩, rfl⟩, rfl⟩)
    (fun
      | _, d, _, hd, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, ⟨x, hx, rfl⟩, ⟨_, t, ⟨a, ha, rfl⟩, ht, rfl⟩, rfl⟩, rfl⟩ =>
        have ht := List.forall_mem_append.mpr ⟨ht, List.forall_mem_singleton.mpr hd⟩
        ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, ⟨x, hx, rfl⟩, ⟨_, t ++ [d], ⟨a, ha, rfl⟩, ht, rfl⟩, rfl⟩, rfl⟩)
  mpr
    | ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, ⟨x, hx, rfl⟩, ⟨_, t, ⟨a, ha, rfl⟩, ht, rfl⟩, rfl⟩, e⟩ =>
      e ▸ show HexadecimalConstant (['0', x, a] ++ t) from
      (Star.single_iff.mpr ht).foldl (fun | s, _, hs, ⟨d, hd, e⟩ => e ▸ .tail s d hs hd) (head x a hx ha)
