import C17.Impl.FiniteStream

/-! # Byte arrays as finite streams of characters

A cursor reads a `ByteArray` one byte per character, as Latin-1, so ASCII reads as itself: the
character stream of the bytes before any decoding, for examples and for lexers that need no more. -/

namespace ByteArray

/-- A position in `a`. At runtime a cursor is just an unboxed `USize`: the proofs are erased, and
`a` reaches a specialized loop as an ordinary parameter rather than through the cursor. -/
structure Cursor (a : ByteArray) where
  pos : USize
  pos_le : pos.toNat ≤ a.size
  /-- Holds for everything in memory, since `USize` can count all of memory. -/
  size_lt : a.size < USize.size

namespace Cursor

variable {a : ByteArray}

@[inline] def start (a : ByteArray) (h : a.size < USize.size) : Cursor a :=
  ⟨0, USize.toNat_zero ▸ Nat.zero_le a.size, h⟩

theorem lt_size (c : Cursor a) (h : c.pos < a.usize) : c.pos.toNat < a.size :=
  Nat.lt_of_lt_of_eq (USize.lt_iff_toNat_lt.mp h) (USize.toNat_ofNat_of_lt' c.size_lt)

theorem toNat_succ (c : Cursor a) (h : c.pos < a.usize) : (c.pos + 1).toNat = c.pos.toNat + 1 :=
  (USize.toNat_add c.pos 1).trans <|
    USize.toNat_one.symm ▸ Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (c.lt_size h) c.size_lt)

/-- The next byte as a character, and the cursor after it. -/
@[inline] def next? (c : Cursor a) : Option (Char × Cursor a) :=
  if h : c.pos < a.usize then
    some (Char.ofUInt8 (a.uget c.pos (c.lt_size h)), ⟨c.pos + 1, c.toNat_succ h ▸ c.lt_size h, c.size_lt⟩)
  else none

open FiniteStream in
instance : FiniteStream (Cursor a) Char where
  next?
  toList c := (a.data.toList.drop c.pos.toNat).map Char.ofUInt8
  toList_eq c := by
    by_cases h : c.pos < a.usize
    · have hl : c.pos.toNat < a.data.toList.length := by simpa using c.lt_size h
      have e : next? c = some (Char.ofUInt8 (a.uget c.pos (c.lt_size h)),
          ⟨c.pos + 1, c.toNat_succ h ▸ c.lt_size h, c.size_lt⟩) := by
        unfold next?; split
        · rfl
        · contradiction
      rw [e]
      show _ = _ :: ((a.data.toList.drop (c.pos + 1).toNat).map Char.ofUInt8)
      rw [c.toNat_succ h, List.drop_eq_getElem_cons hl, List.map_cons]
      rfl
    · have e : next? c = none := by
        unfold next?; split
        · contradiction
        · rfl
      rw [e]
      have : a.data.toList.length ≤ c.pos.toNat := by
        simp only [Array.length_toList] at *
        exact Nat.le_of_not_lt fun hlt => h (USize.lt_iff_toNat_lt.mpr
          (Nat.lt_of_lt_of_eq hlt (USize.toNat_ofNat_of_lt' c.size_lt).symm))
      show (a.data.toList.drop c.pos.toNat).map Char.ofUInt8 = []
      simp [List.drop_eq_nil_of_le this]

theorem toList_start (h : a.size < USize.size) :
    FiniteStream.toList (start a h) = a.data.toList.map Char.ofUInt8 := by
  simp [FiniteStream.toList, start]

end Cursor

/-- The start of `a`, if `a` fits in memory (always, at runtime). -/
@[inline] def cursor? (a : ByteArray) : Option (Cursor a) :=
  if h : a.size < USize.size then some (.start a h) else none

end ByteArray
