module

public import C17.Impl.FiniteStream
public import C17.Impl.Small

@[expose] public section

namespace ByteArray

/-- A position in `a`. At runtime a cursor is just an unboxed `USize`: the proof is erased, and
`a` reaches a specialized loop as an ordinary parameter rather than through the cursor. -/
structure Cursor (a : Small) where
  pos : USize
  pos_le : pos ≤ a.usize

namespace Cursor

@[inline]
def start (a : Small) : Cursor a := ⟨0, USize.zero_le⟩

variable {a : Small} {c : Cursor a}

theorem succ_le (h : c.pos < a.usize) : c.pos + 1 ≤ a.usize :=
  USize.le_iff_toNat_le.mpr (Eq.subst (motive := (· ≤ a.usize.toNat))
    (USize.toNat_succ_of_lt_usize h).symm (USize.lt_iff_toNat_lt.mp h))

@[inline]
def next? (c : Cursor a) : Option (Char × Cursor a) :=
  if h : c.pos < a.usize then
    some ⟨Char.ofUInt8 (a.bytes.uget c.pos (a.lt_iff.mp h)), c.pos + 1, c.succ_le h⟩
  else none

instance : FiniteStream (Cursor a) Char where
  next?
  toList c := (a.bytes.data.toList.drop c.pos.toNat).map Char.ofUInt8
  toList_eq c := by
    if h : c.pos < a.usize then
      have hl : c.pos.toNat < a.bytes.data.toList.length := by simpa using a.lt_iff.mp h
      rw [show next? c = some _ from dite_eq_left h]
      show _ = _ :: ((a.bytes.data.toList.drop (c.pos + 1).toNat).map Char.ofUInt8)
      rw [USize.toNat_succ_of_lt_usize h, List.drop_eq_getElem_cons hl, List.map_cons]; rfl
    else
      rw [show next? c = none from dite_eq_right h]
      show (a.bytes.data.toList.drop c.pos.toNat).map Char.ofUInt8 = []
      simp [List.drop_eq_nil_of_le (show a.bytes.data.toList.length ≤ c.pos.toNat by
        simpa using Nat.le_of_not_lt (mt a.lt_iff.mpr h))]

theorem toList_start : FiniteStream.toList (start a) = a.bytes.data.toList.map Char.ofUInt8 := by
  simp [FiniteStream.toList, start]

end Cursor
end ByteArray
