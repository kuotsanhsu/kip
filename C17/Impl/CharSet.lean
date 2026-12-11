module

@[expose] public section

/-! # Character sets

Finite unions of character ranges, to check that lexers compose without losing longest match. -/

theorem Char.le_iff_toNat_le {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat :=
  Char.le_def.trans UInt32.le_iff_toNat_le

theorem Char.toNat_le_max (c : Char) : c.toNat ≤ 0x10FFFF := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  exact Nat.le_of_lt_succ (h.elim (Nat.lt_trans · (by decide)) (·.2))

/-- A finite union of character ranges. -/
abbrev CharSet := List (Char × Char)

namespace CharSet

/-- The last character. -/
def maxChar : Char := .ofNat 0x10FFFF

theorem toNat_maxChar : maxChar.toNat = 0x10FFFF := by decide

/-- `c` lies in one of the ranges. -/
def Mem (s : CharSet) (c : Char) : Prop := ∃ r ∈ s, r.1 ≤ c ∧ c ≤ r.2

/-- Decidable membership in `s`. -/
@[inline] def contains (s : CharSet) (c : Char) : Bool :=
  s.any fun r => decide (r.1 ≤ c ∧ c ≤ r.2)

theorem contains_iff {s : CharSet} {c : Char} : s.contains c = true ↔ s.Mem c := by
  simp [contains, Mem]

instance (s : CharSet) (c : Char) : Decidable (s.Mem c) :=
  decidable_of_iff (s.contains c = true) contains_iff

/-- No range of `s` overlaps a range of `t`. -/
def Disjoint (s t : CharSet) : Bool := s.all fun a => t.all fun b => a.2 < b.1 || b.2 < a.1

/-- All characters. -/
def univ : CharSet := [('\x00', maxChar)]

variable {s t : CharSet} {c : Char}

@[simp] theorem mem_nil : ¬Mem [] c := fun ⟨_, h, _⟩ => nomatch h

@[simp] theorem mem_cons {r} : Mem (r :: s) c ↔ (r.1 ≤ c ∧ c ≤ r.2) ∨ Mem s c where
  mp | ⟨_, .head _, h⟩ => .inl h | ⟨r', .tail _ h', h⟩ => .inr ⟨r', h', h⟩
  mpr | .inl h => ⟨r, .head s, h⟩ | .inr ⟨r', h', h⟩ => ⟨r', .tail r h', h⟩

@[simp] theorem mem_append : Mem (s ++ t) c ↔ Mem s c ∨ Mem t c where
  mp | ⟨r, hr, h⟩ => (List.mem_append.mp hr).imp (⟨r, ·, h⟩) (⟨r, ·, h⟩)
  mpr
    | .inl ⟨r, hr, h⟩ => ⟨r, List.mem_append_left t hr, h⟩
    | .inr ⟨r, hr, h⟩ => ⟨r, List.mem_append_right s hr, h⟩

theorem mem_univ (c : Char) : univ.Mem c :=
  ⟨_, .head [], Char.le_iff_toNat_le.mpr (Nat.zero_le _),
    Char.le_iff_toNat_le.mpr (Eq.subst (motive := (c.toNat ≤ ·)) toNat_maxChar.symm c.toNat_le_max)⟩

theorem Disjoint.elim (h : Disjoint s t) : s.Mem c → t.Mem c → False
  | ⟨a, ha, h₁, h₂⟩, ⟨b, hb, h₃, h₄⟩ =>
    (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)).elim
      (fun h => Char.not_lt.mpr (Char.le_trans h₃ h₂) (of_decide_eq_true h))
      (fun h => Char.not_lt.mpr (Char.le_trans h₁ h₄) (of_decide_eq_true h))

end CharSet

/-- Proves `s.Mem c` for literal ranges `s`, from hypotheses on `c` that compare it with literal
characters: arithmetic on code points. -/
macro "char_ranges" c:term : tactic => `(tactic| (
  have := Char.toNat_le_max $c
  simp only [CharSet.mem_cons, CharSet.mem_nil, or_false, Char.le_iff_toNat_le, ne_eq,
    ← Char.toNat_inj, Char.reduceToNat, CharSet.toNat_maxChar] at *
  omega))

/-- A character class with ranges covering it, for checking that lexers compose. -/
class CharClass (p : Char → Prop) where
  ranges : CharSet
  mem c : p c → ranges.Mem c

instance (d : Char) : CharClass (· = d) where
  ranges := [(d, d)]
  mem | _, rfl => ⟨_, .head [], d.le_refl, d.le_refl⟩
