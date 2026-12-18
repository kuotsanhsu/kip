module

@[expose] public section

/-- An index moved `k > 0` on is nearer the bound `n`: the measure of a loop over indices. -/
theorem Nat.sub_lt_of_eq_add {n i j k : Nat} (h : i < n) (hk : 0 < k) (e : j = i + k) : n - j < n - i :=
  Eq.subst (motive := fun m => n - m < n - i) e.symm (Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right hk))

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

namespace ByteArray

recall String.toByteArray

theorem toNat_usize_of_lt {a : ByteArray} (hs : a.size < USize.size) : a.usize.toNat = a.size :=
  USize.toNat_ofNat_of_lt hs

theorem lt_usize_iff {a : ByteArray} (hs : a.size < USize.size) {i : USize} : i < a.usize ↔ i.toNat < a.size :=
  USize.lt_iff_toNat_lt.trans $ iff_of_eq $ congrArg i.toNat.lt (toNat_usize_of_lt hs)

structure Small where
  bytes : ByteArray
  small : bytes.size < USize.size

namespace Small

def usize (a : Small) : USize := USize.ofNatLT a.bytes.size a.small

theorem toNat_usize (a : Small) : a.usize.toNat = a.bytes.size := USize.toNat_ofNatLT

theorem lt_iff {a : Small} {i : USize} : i < a.usize ↔ i.toNat < a.bytes.size :=
  calc i < a.usize
   _ ↔ i.toNat < a.usize.toNat := USize.lt_iff_toNat_lt
   _ = (i.toNat < a.bytes.size) := congrArg i.toNat.lt a.toNat_usize

@[inline]
def usizeFast (a : Small) : USize := a.bytes.usize

@[csimp]
theorem usize_eq_usizeFast : @usize = @usizeFast :=
  funext fun a => USize.toNat_inj.mp $ a.toNat_usize.trans (toNat_usize_of_lt a.small).symm

end Small

end ByteArray

/-- If `decide+kernel` runs out of resources be it time or recursion depth, opt in `native_decide`
at site of use as such:
```lean
local macro_rules | `(tactic| to_small_tactic) =>
  `(tactic| exact Nat.lt_of_lt_of_le (by native_decide) USize.le_size)
```
-/
macro "to_small_tactic" : tactic => `(tactic| first
  | assumption
  | exact Nat.lt_of_lt_of_le (by decide +kernel) USize.le_size
  | fail "to_small_tactic: cannot show that utf8ByteSize of a String is less than USize.size"
)

namespace String

@[inline]
def toSmall (s : String) (h : s.utf8ByteSize < USize.size := by to_small_tactic) :
    ByteArray.Small :=
  ⟨s.toByteArray, trans size_toByteArray h⟩

end String
