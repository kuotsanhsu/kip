module

public import C17.Data.Nat
public import C17.Data.USize

namespace ByteArray

recall String.toByteArray

public
theorem toNat_usize_of_lt {a : ByteArray} (hs : a.size < USize.size) : a.usize.toNat = a.size :=
  USize.toNat_ofNat_of_lt hs

/-- Also for an array too large for `USize`, whose `usize` is less than its size. -/
public
theorem lt_of_lt_usize {a : ByteArray} {i : USize} (h : i < a.usize) : i.toNat < a.size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)

public
theorem lt_usize_iff {a : ByteArray} (hs : a.size < USize.size) {i : USize} : i < a.usize ↔ i.toNat < a.size :=
  USize.lt_iff_toNat_lt.trans $ iff_of_eq $ congrArg i.toNat.lt (toNat_usize_of_lt hs)

public
structure Small where
  bytes : ByteArray
  small : bytes.size < USize.size

namespace Small

public
def usize (a : Small) : USize := USize.ofNatLT a.bytes.size a.small

theorem toNat_usize (a : Small) : a.usize.toNat = a.bytes.size := USize.toNat_ofNatLT

public
theorem lt_iff {a : Small} {i : USize} : i < a.usize ↔ i.toNat < a.bytes.size :=
  calc i < a.usize
   _ ↔ i.toNat < a.usize.toNat := USize.lt_iff_toNat_lt
   _ = (i.toNat < a.bytes.size) := congrArg i.toNat.lt a.toNat_usize

@[inline]
public
def usizeFast (a : Small) : USize := a.bytes.usize

@[csimp]
public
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
public
def toSmall (s : String) (h : s.utf8ByteSize < USize.size := by to_small_tactic) :
    ByteArray.Small :=
  ⟨s.toByteArray, trans size_toByteArray h⟩

end String
