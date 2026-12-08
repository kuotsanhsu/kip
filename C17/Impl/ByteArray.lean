import C17.Impl.FiniteStream

namespace ByteArray

recall String.toByteArray

structure Small where
  bytes : ByteArray
  small : bytes.size < USize.size

namespace Small

def usize (a : Small) : USize := USize.ofNatLT a.bytes.size a.small

theorem toNat_usize (a : Small) : a.usize.toNat = a.bytes.size := USize.toNat_ofNatLT

@[inline]
def usizeFast (a : Small) : USize := a.bytes.usize

@[csimp]
theorem usize_eq_usizeFast : @usize = @usizeFast := by
  funext a
  exact USize.toNat_inj.mp (a.toNat_usize.trans (USize.toNat_ofNat_of_lt' a.small).symm)

end Small

/-- A position in `a`. At runtime a cursor is just an unboxed `USize`: the proof is erased, and
`a` reaches a specialized loop as an ordinary parameter rather than through the cursor. -/
structure Cursor (a : Small) where
  pos : USize
  pos_le : pos ≤ a.usize

namespace Cursor

@[inline]
def start (a : Small) : Cursor a := ⟨0, USize.zero_le⟩

variable {a : Small} {c : Cursor a}

theorem lt_size (h : c.pos < a.usize) : c.pos.toNat < a.bytes.size :=
  calc c.pos.toNat
   _ < a.usize.toNat := USize.lt_iff_toNat_lt.mp h
   _ = a.bytes.size := a.toNat_usize

theorem toNat_succ (h : c.pos < a.usize) : (c.pos + 1).toNat = c.pos.toNat + 1 :=
  calc (c.pos + 1).toNat
   _ = (c.pos.toNat + USize.toNat 1) % USize.size := c.pos.toNat_add 1
   _ = (c.pos.toNat + 1) % USize.size := USize.toNat_one.symm.rec rfl
   _ = c.pos.toNat + 1 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (c.lt_size h) a.small)

theorem succ_le (h : c.pos < a.usize) : c.pos + 1 ≤ a.usize :=
  suffices _ from USize.le_iff_toNat_le.mpr this
  calc (c.pos + 1).toNat
   _ = c.pos.toNat + 1 := c.toNat_succ h
   _ ≤ a.usize.toNat := USize.lt_iff_toNat_lt.mp h

@[inline]
def next? (c : Cursor a) : Option (Char × Cursor a) :=
  if h : c.pos < a.usize then
    some ⟨Char.ofUInt8 (a.bytes.uget c.pos (c.lt_size h)), c.pos + 1, c.succ_le h⟩
  else none

instance : FiniteStream (Cursor a) Char where
  next?
  toList c := (a.bytes.data.toList.drop c.pos.toNat).map Char.ofUInt8
  toList_eq c :=
    if h : c.pos < a.usize then
      have hl : c.pos.toNat < a.bytes.data.toList.length := by simpa using c.lt_size h
      have e : next? c = some (Char.ofUInt8 (a.bytes.uget c.pos (c.lt_size h)), ⟨c.pos + 1, c.succ_le h⟩) := by
        unfold next?; split
        · rfl
        · contradiction
      by
      rw [e]
      show _ = _ :: ((a.bytes.data.toList.drop (c.pos + 1).toNat).map Char.ofUInt8)
      rw [c.toNat_succ h, List.drop_eq_getElem_cons hl, List.map_cons]
      rfl
    else
      have e : next? c = none := by
        unfold next?; split
        · contradiction
        · rfl
      by
      rw [e]
      have : a.bytes.data.toList.length ≤ c.pos.toNat := by
        simp only [Array.length_toList] at *
        exact Nat.le_of_not_lt fun hlt => h (USize.lt_iff_toNat_lt.mpr (a.toNat_usize ▸ hlt))
      show (a.bytes.data.toList.drop c.pos.toNat).map Char.ofUInt8 = []
      simp [List.drop_eq_nil_of_le this]

theorem toList_start : FiniteStream.toList (start a) = a.bytes.data.toList.map Char.ofUInt8 := by
  simp [FiniteStream.toList, start]

end Cursor

end ByteArray

/-- If `decide+kernel` runs out of resources be it time or recursion depth, opt in `native_decide` at
site of use as such:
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

@[inline]
def String.toSmall (s : String) (h : s.utf8ByteSize < USize.size := by to_small_tactic) : ByteArray.Small :=
  ⟨s.toByteArray, trans String.size_toByteArray h⟩
