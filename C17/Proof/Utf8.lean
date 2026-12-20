module

public import C17.Impl.Utf8

/-! # The UTF-8 cursor reads the file's characters -/

namespace Utf8.Cursor

variable {s : Source}

/-- **The cursor reads the file's characters.** Encoded again, they are exactly the bytes from the
cursor on. -/
public
theorem utf8Encode_toList (c : Cursor s) :
    (toList c).utf8Encode = s.bytes.extract c.pos.toNat s.bytes.size :=
  match h : c.next? with
  | none =>
    have := next?_eq_none h
    have e : toList c = [] := FiniteStream.next?_eq_none (s := c).mp h
    calc (toList c).utf8Encode
     _ = List.utf8Encode [] := congrArg List.utf8Encode e
     _ = .empty := List.utf8Encode_nil
     _ = s.bytes.extract c.pos.toNat s.bytes.size := (ByteArray.extract_eq_empty_iff.mpr (by omega)).symm
  | some (ch, d) =>
    have ih := utf8Encode_toList d
    have ht : toList c = ch :: toList d :=
      FiniteStream.toList_of_next? (s := c) (t := d) (c := ch) h
    match next?_eq_some h with
    | ⟨hd, e⟩ => by
      simp only [ht, List.utf8Encode_cons, ih, e, ← extract_of_decode hd,
        ← ByteArray.extract_eq_extract_append_extract _ (Nat.le_add_right ..)
          (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)]
termination_by s.bytes.size - c.pos.toNat
decreasing_by exact sub_lt_of_next? h

/-- The characters of a whole source, encoded again, are its bytes. -/
public
theorem utf8Encode_toList_start (s : Source) : (toList (start s)).utf8Encode = s.bytes :=
  (utf8Encode_toList _).trans (by simp [pos_start, ByteArray.extract_zero_size])

end Utf8.Cursor
