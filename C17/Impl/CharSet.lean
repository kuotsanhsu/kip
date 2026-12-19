module

public import C17.Data.Char

/-! # Character sets

Finite unions of character ranges, to check that lexers compose without losing longest match. -/

/-- A finite union of character ranges. -/
public
abbrev CharSet := List (Char × Char)

namespace CharSet

/-- The last character. -/
@[expose]
public
def maxChar : Char := .ofNat 0x10FFFF

public
theorem toNat_maxChar : maxChar.toNat = 0x10FFFF := by decide

/-- `c` lies in one of the ranges. -/
@[expose]
public
def Mem (s : CharSet) (c : Char) : Prop := ∃ r ∈ s, r.1 ≤ c ∧ c ≤ r.2

/-- Decidable membership in `s`. -/
@[expose, inline]
public
def contains (s : CharSet) (c : Char) : Bool :=
  s.any fun r => decide (r.1 ≤ c ∧ c ≤ r.2)

public
theorem contains_iff {s : CharSet} {c : Char} : s.contains c = true ↔ s.Mem c :=
  List.any_eq_true.trans (exists_congr fun _ => and_congr_right fun _ => decide_eq_true_iff)

public
instance (s : CharSet) (c : Char) : Decidable (s.Mem c) :=
  decidable_of_iff (s.contains c = true) contains_iff

/-- No range of `s` overlaps a range of `t`. -/
@[expose]
public
def Disjoint (s t : CharSet) : Bool := s.all fun a => t.all fun b => a.2 < b.1 || b.2 < a.1

/-- All characters. -/
public
def univ : CharSet := [('\x00', maxChar)]

variable {s t : CharSet} {c : Char}

@[simp]
public
theorem mem_nil : ¬Mem [] c := fun ⟨_, h, _⟩ => nomatch h

@[simp]
public
theorem mem_cons {r} : Mem (r :: s) c ↔ (r.1 ≤ c ∧ c ≤ r.2) ∨ Mem s c where
  mp | ⟨_, .head _, h⟩ => .inl h | ⟨r', .tail _ h', h⟩ => .inr ⟨r', h', h⟩
  mpr | .inl h => ⟨r, .head s, h⟩ | .inr ⟨r', h', h⟩ => ⟨r', .tail r h', h⟩

@[simp]
public
theorem mem_append : Mem (s ++ t) c ↔ Mem s c ∨ Mem t c where
  mp | ⟨r, hr, h⟩ => (List.mem_append.mp hr).imp (⟨r, ·, h⟩) (⟨r, ·, h⟩)
  mpr
    | .inl ⟨r, hr, h⟩ => ⟨r, List.mem_append_left t hr, h⟩
    | .inr ⟨r, hr, h⟩ => ⟨r, List.mem_append_right s hr, h⟩

public
theorem mem_univ (c : Char) : univ.Mem c :=
  ⟨_, .head [], Char.le_iff_toNat_le.mpr (Nat.zero_le _),
    Char.le_iff_toNat_le.mpr (Eq.subst (motive := (c.toNat ≤ ·)) toNat_maxChar.symm c.toNat_le_max)⟩

/-- If each range of `s` is one character, and `p` holds of each, then it holds of all of `s`. -/
public
theorem Mem.singletons (p : Char → Bool) (hc : s.Mem c)
    (h : ∀ r ∈ s, r.1 = r.2 ∧ p r.1 = true := by decide) : p c = true :=
  match hc with
  | ⟨(a, b), hr, h1, h2⟩ => match b, h (a, b) hr, h2 with
    | _, ⟨rfl, hp⟩, h2 => (Char.le_antisymm h1 h2).subst (motive := (p · = true)) hp

public
theorem Mem.of_singletons {p : Char → Bool}
    (h : ∀ r ∈ s, r.1 = r.2 ∧ p r.1 = true := by decide) : ∀ c, s.Mem c → p c = true :=
  fun _ hc => hc.singletons p h

public
theorem Disjoint.elim (h : Disjoint s t) : s.Mem c → t.Mem c → False
  | ⟨a, ha, h₁, h₂⟩, ⟨b, hb, h₃, h₄⟩ =>
    (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)).elim
      (fun h => Char.not_lt.mpr (Char.le_trans h₃ h₂) (of_decide_eq_true h))
      (fun h => Char.not_lt.mpr (Char.le_trans h₁ h₄) (of_decide_eq_true h))

end CharSet

/-- Proves `s.Mem c` for literal ranges `s`, from hypotheses on `c` that compare it with literal
characters: arithmetic on code points. -/
macro "char_ranges " c:ident : tactic => `(tactic| (
  have := Char.toNat_le_max $c
  simp only [CharSet.mem_cons, CharSet.mem_nil, or_false, Char.le_iff_toNat_le, ne_eq,
    ← Char.toNat_inj, Char.reduceToNat, CharSet.toNat_maxChar] at *
  omega))
/-- `char_ranges c`, unfolding the definitions `ls` in the hypotheses first. -/
macro "char_ranges " c:ident " [" ls:Lean.Parser.Tactic.simpLemma,+ "]" : tactic => `(tactic| (
  have := Char.toNat_le_max $c
  simp only [CharSet.mem_cons, CharSet.mem_nil, or_false, Char.le_iff_toNat_le, ne_eq,
    ← Char.toNat_inj, Char.reduceToNat, CharSet.toNat_maxChar, $ls,*] at *
  omega))

/-- A character class with ranges covering it, for checking that lexers compose. -/
public
class CharClass (p : Char → Prop) where
  ranges : CharSet
  mem c : p c → ranges.Mem c

public
instance (d : Char) : CharClass (· = d) where
  ranges := [(d, d)]
  mem | _, rfl => ⟨_, .head [], d.le_refl, d.le_refl⟩

/-- The character class of two characters. -/
public
abbrev CharClass.two (a b : Char) : CharClass (fun c => c = a ∨ c = b) where
  ranges := [(a, a), (b, b)]
  mem
    | _, .inl rfl => ⟨_, .head _, a.le_refl, a.le_refl⟩
    | _, .inr rfl => ⟨_, .tail _ (.head []), b.le_refl, b.le_refl⟩

/-- The character class of either of two. -/
public
abbrev CharClass.or (p q : Char → Prop) [CharClass p] [CharClass q] :
    CharClass fun c => p c ∨ q c where
  ranges := ranges p ++ ranges q
  mem _ := CharSet.mem_append.mpr ∘ Or.imp (mem _) (mem _)

/-- A member of a class is none of the characters its ranges leave out. -/
public
theorem CharClass.ne {p : Char → Prop} [CharClass p] {c d : Char} (h : p c)
    (hd : CharSet.Disjoint (ranges p) [(d, d)] := by decide) : c ≠ d :=
  CharSet.Disjoint.elim hd (mem c h) ∘ @mem (· = d) _ c
