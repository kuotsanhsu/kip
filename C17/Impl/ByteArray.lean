module

public import C17.Impl.FiniteStream
public import C17.Impl.Small

namespace ByteArray

/-- A position in `a`. At runtime a cursor is just an unboxed `USize`: the proof is erased, and
`a` reaches a specialized loop as an ordinary parameter rather than through the cursor. -/
public
structure Cursor (a : Small) where
  pos : USize
  pos_le : pos ≤ a.usize

namespace Cursor

@[inline]
public
def start (a : Small) : Cursor a := ⟨0, USize.zero_le⟩

variable {a : Small} {c : Cursor a}

public
theorem succ_le (h : c.pos < a.usize) : c.pos + 1 ≤ a.usize :=
  USize.le_iff_toNat_le.mpr (Eq.subst (motive := (· ≤ a.usize.toNat))
    (USize.toNat_succ_of_lt_usize h).symm (USize.lt_iff_toNat_lt.mp h))

@[expose, inline]
public
def next? (c : Cursor a) : Option (Char × Cursor a) :=
  if h : c.pos < a.usize then
    some ⟨Char.ofUInt8 (a.bytes.uget c.pos (a.lt_iff.mp h)), c.pos + 1, c.succ_le h⟩
  else none

public
instance : FiniteStream (Cursor a) Char where
  next?
  toList c := (a.bytes.data.toList.drop c.pos.toNat).map Char.ofUInt8
  toList_eq c := next?.fun_cases_unfolding c
    (fun o => (a.bytes.data.toList.drop c.pos.toNat).map Char.ofUInt8 =
      o.elim [] fun p => p.1 :: (a.bytes.data.toList.drop p.2.pos.toNat).map Char.ofUInt8)
    (fun h =>
      have hl : c.pos.toNat < a.bytes.data.toList.length := by simpa using a.lt_iff.mp h
      congrArg (List.map Char.ofUInt8) $ (List.drop_eq_getElem_cons hl).trans $
        congrArg (_ :: a.bytes.data.toList.drop ·) (USize.toNat_succ_of_lt_usize h).symm)
    (fun h => congrArg (List.map Char.ofUInt8) $ List.drop_eq_nil_of_le $ by
      simpa using Nat.le_of_not_lt (mt a.lt_iff.mpr h))

public
theorem toList_start : FiniteStream.toList (start a) = a.bytes.data.toList.map Char.ofUInt8 :=
  congrArg (List.map Char.ofUInt8) a.bytes.data.toList.drop_zero

end Cursor
end ByteArray
