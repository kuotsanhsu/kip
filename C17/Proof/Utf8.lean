module

public import C17.Impl.Utf8

@[expose] public section

/-! # The UTF-8 cursor reads the file's characters -/

open FiniteStream

namespace Utf8

namespace Cursor

variable {s : Source}

/-- **The cursor reads the file's characters.** Encoded again, they are exactly the bytes from the
cursor on. -/
theorem utf8Encode_toList (c : Cursor s) :
    (toList c).utf8Encode = s.bytes.extract c.pos.toNat s.bytes.size := by
  fun_induction toList with
  | case1 c h =>
    rw [List.utf8Encode_nil]
    have := next?_eq_none h
    exact (ByteArray.extract_eq_empty_iff.mpr (by omega)).symm
  | case2 c ch d h ih =>
    obtain ⟨hd, e⟩ := next?_eq_some h
    rw [List.utf8Encode_cons, ih, e, ← extract_of_decode hd,
      ← ByteArray.extract_eq_extract_append_extract _ (Nat.le_add_right ..)
        (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)]

/-- The characters of a whole source, encoded again, are its bytes. -/
theorem utf8Encode_toList_start (s : Source) : (toList (start s)).utf8Encode = s.bytes := by
  rw [utf8Encode_toList]; simp [start, ByteArray.extract_zero_size]

end Cursor

end Utf8
