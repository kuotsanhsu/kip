module

namespace Char

public
theorem le_iff_toNat_le {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat :=
  le_def.trans UInt32.le_iff_toNat_le

public
theorem toNat_le_max (c : Char) : c.toNat ≤ 0x10FFFF :=
  Nat.le_of_lt_succ (Or.elim c.valid (Nat.lt_trans · (by decide)) (·.2))

end Char
