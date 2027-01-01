module

public import C17.Impl.Plain.Pred
public import C17.Decidable.Characters
public import C17.Decidable.PreprocessingToken

/-! # Plain bytes and the characters they are

Each class of bytes is the class of characters that the grammar names, by arithmetic; and a byte of a
class is no character that the class leaves out (`Plain.ne`), which asks the class about that one
character. Nothing here but `or_0x20` is checked for all 256 bytes. -/

namespace Plain

variable {P : UInt8 → Bool} {b : UInt8} {c : Char}

/-- A byte of a class is no character that the class leaves out. -/
public
theorem ne (h : P b) (hc : P c.toUInt8 = false) : Char.ofUInt8 b ≠ c := fun e =>
  have : c.toUInt8 = b := e ▸ UInt8.toUInt8_toUInt32 b
  Bool.false_ne_true $ hc.symm.trans $ this ▸ h

/-- A byte that a class leaves out is no character of it. -/
public
theorem ne_of_not (h : P b = false) (hc : P c.toUInt8) : Char.ofUInt8 b ≠ c :=
  ne (P := (!P ·)) (congrArg (!·) h) (congrArg (!·) hc)

/-- A byte is `*` or `/` exactly when its character is. -/
public
theorem beq_star_slash b : (Char.ofUInt8 b == '*') = (b == 0x2A) ∧ (Char.ofUInt8 b == '/') = (b == 0x2F) :=
  ⟨rfl, rfl⟩

/-! ## The classes of the grammar -/

theorem le_char : c ≤ Char.ofUInt8 b ↔ c.toNat ≤ b.toNat := .rfl
theorem char_le : Char.ofUInt8 b ≤ c ↔ b.toNat ≤ c.toNat := .rfl
theorem char_eq : Char.ofUInt8 b = c ↔ b.toNat = c.toNat := Char.toNat_inj.symm

/-- `||| 0x20` makes a letter lower case: it adds `0x20`, if it is not there. -/
theorem or_0x20 : ∀ n < 256, n ||| 0x20 = n + 0x20 * (1 - n / 0x20 % 2) := by decide +kernel

/-- Membership in a class, of bytes or of characters, is a linear fact about the byte's value. -/
local macro "byte_arith" b:term : tactic => `(tactic| (
  have := or_0x20 _ (UInt8.toNat_lt $b)
  have := UInt8.toNat_lt $b
  simp [isSpace, isNondigit, isDigit, Nondigit, Digit, WhiteSpace.iff, le_char, char_le, char_eq,
    UInt8.lt_iff_toNat_lt, UInt8.toNat_sub, ← UInt8.toNat_inj]
  omega))

public
theorem digit_iff b : isDigit b ↔ Digit (Char.ofUInt8 b) := by byte_arith b
public
theorem nondigit_iff b : isNondigit b ↔ Nondigit (Char.ofUInt8 b) := by byte_arith b
public
theorem space_iff b : isSpace b ↔ WhiteSpace (Char.ofUInt8 b) := by byte_arith b

public
theorem ident_iff b : isIdent b ↔ Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b) :=
  Bool.or_eq_true_iff.trans $ or_congr (nondigit_iff b) (digit_iff b)

/-! ## Plain bytes -/

public
theorem and_left {p q : Bool} (h : p && q) : p := (Bool.and_eq_true_iff.mp h).left
public
theorem and_right {p q : Bool} (h : p && q) : q := (Bool.and_eq_true_iff.mp h).right

public
theorem lt_of_plain b (h : isPlain b) : b < 0x80 := of_decide_eq_true $ and_left $ and_left h
public
theorem plain_ne b (h : isPlain b) : Char.ofUInt8 b ≠ '?' ∧ Char.ofUInt8 b ≠ '\\' := ⟨ne h rfl, ne h rfl⟩

/-- A class of ASCII without `?` and `\` is plain. -/
theorem plain_of (h : P b) (hlt : b < 0x80) (h₁ : P 0x3F = false) (h₂ : P 0x5C = false) : isPlain b :=
  have ne {d} (hd : P d = false) : b != d := bne_iff_ne.mpr fun e => Bool.false_ne_true $ hd.symm.trans $ e ▸ h
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hlt, ne h₁⟩, ne h₂⟩

theorem lt_of_le (h : Char.ofUInt8 b ≤ c) (hc : c.toNat < 0x80 := by decide) : b < 0x80 :=
  UInt8.lt_iff_toNat_lt.mpr $ Nat.lt_of_le_of_lt h hc

theorem lt_of_eq (e : Char.ofUInt8 b = c) (hc : c.toNat < 0x80 := by decide) : b < 0x80 :=
  UInt8.lt_iff_toNat_lt.mpr $ char_eq.mp e ▸ hc

theorem lt_of_ident (h : isIdent b) : b < 0x80 :=
  match (ident_iff b).mp h with
  | .inl $ .inl e => lt_of_eq e
  | .inl $ .inr $ .inl h | .inl $ .inr $ .inr h | .inr h => lt_of_le h.right

public
theorem plain_of_space b (h : isSpace b) : isPlain b :=
  plain_of h (h₁ := rfl) (h₂ := rfl) $ match WhiteSpace.iff.mp $ (space_iff b).mp h with
    | .inl e | .inr $ .inl e | .inr $ .inr $ .inl e | .inr $ .inr $ .inr $ .inl e | .inr $ .inr $ .inr $ .inr e =>
      lt_of_eq e
public
theorem plain_of_ident b (h : isIdent b) : isPlain b := plain_of h (lt_of_ident h) rfl rfl
public
theorem plain_of_number b (h : isNumber b) : isPlain b :=
  plain_of h ((Bool.or_eq_true_iff.mp h).elim lt_of_ident (eq_of_beq · ▸ by decide)) rfl rfl

public
theorem lineChar b (h : isLineChar b) : isPlain b ∧ Char.ofUInt8 b ≠ '\n' := ⟨and_left h, ne h rfl⟩
public
theorem plain_of_schar b (h : isSChar b) : isPlain b := and_left $ and_left h
public
theorem plain_of_cchar b (h : isCChar b) : isPlain b := and_left $ and_left h

end Plain
