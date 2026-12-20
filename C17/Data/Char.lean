module

namespace Char

public
theorem le_iff_toNat_le {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat := le_def

@[expose]
public
def maxValue : Char := .ofNat 0x10FFFF

@[simp]
public
theorem maxValue_toNat : maxValue.toNat = 0x10FFFF := rfl

-- Init/Data/String/Decode.lean: Char.toNat_le
public
theorem toNat_le (c : Char) : c.toNat ≤ 0x10FFFF :=
  Nat.le_of_lt_succ (c.valid.elim (Nat.lt_trans · (by decide)) And.right)

end Char
