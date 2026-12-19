module

@[expose] public section

namespace USize

variable {i j : USize} {n : Nat}

theorem toNat_add_of_lt (h : i.toNat + n < USize.size) : (i + n.toUSize).toNat = i.toNat + n :=
  have : size = 2 ^ System.Platform.numBits := rfl
  calc (i + n.toUSize).toNat
   _ = (i.toNat + n.toUSize.toNat) % size := USize.toNat_add i n.toUSize
   _ = (i.toNat + n) % size := congrArg (fun m => (i.toNat + m) % size) (toNat_ofNat_of_lt' (by omega))
   _ = i.toNat + n := Nat.mod_eq_of_lt h

theorem toNat_succ_of_lt (h : i.toNat + 1 < USize.size) : (i + 1).toNat = i.toNat + 1 :=
  toNat_add_of_lt h

theorem toNat_succ_of_lt_usize (h : i < j) : (i + 1).toNat = i.toNat + 1 :=
  toNat_succ_of_lt $ Nat.lt_of_le_of_lt (USize.lt_iff_toNat_lt.mp h) j.toBitVec.isLt

end USize
