module

public import C17.Impl.Phases
public import C17.Proof.Utf8

@[expose] public section

/-! # Physical lines

**6.10.4p2**: the line number of a token is one more than the number of new-line characters read or
introduced in translation phase 1 before it. `LineCounter` counts new-line bytes instead, from
byte offsets, once per lexeme. This module shows the two agree:

* `countNewLines_eq`: `countNewLines` counts the bytes 10 between two offsets;
* `LineCounter.advance_line`: a counter that holds the new-line bytes before its offset still does
  after `advance`;
* `count_utf8Encode`: in UTF-8 the byte 10 encodes `'\n'` and is in no other character, so a
  valid prefix of the file has as many new-line bytes as new-line characters;
* `Utf8.Cursor.newLines`: before any cursor, the characters read have as many new-lines as the
  bytes before its offset;
* `count_trigraphs`: replacing trigraph sequences neither adds nor removes new-lines.

So the counter's line at a lexeme is the number of new-lines phase 1 read before it, counted from 0;
spliced new-lines count, as 6.10.4p2 requires. -/

open FiniteStream

/-! ## Counting bytes -/

theorem toNat_succ_of_lt {i j : USize} (h : i < j) : (i + 1).toNat = i.toNat + 1 := by
  have hj : j.toNat < 2 ^ System.Platform.numBits := j.toBitVec.isLt
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by have := USize.lt_iff_toNat_lt.mp h; omega)

/-- **`countNewLines` counts the bytes 10** from offset `i` up to `j`, onto `n`. -/
theorem countNewLines_eq (a : ByteArray) (i j : USize) (n : Nat) :
    countNewLines a i j n = n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10 := by
  fun_induction countNewLines a i j n with
  | case1 i n h ih =>
    simp only [dite_eq_ite] at ih
    rw [ih, toNat_succ_of_lt h.1]
    have hl : i.toNat < a.data.toList.length := by simpa using h.2
    have hj := USize.lt_iff_toNat_lt.mp h.1
    rw [List.drop_eq_getElem_cons hl, show j.toNat - i.toNat = (j.toNat - (i.toNat + 1)) + 1 by omega,
      List.take_succ_cons, List.count_cons]
    have : a.uget i h.2 = a.data.toList[i.toNat] := by simp [ByteArray.uget]
    split <;> simp_all <;> omega
  | case2 i n h =>
    by_cases hj : i < j
    · have : a.data.toList.length ≤ i.toNat := by simp at h ⊢; exact h hj
      simp [List.drop_eq_nil_of_le this]
    · have : j.toNat - i.toNat = 0 := by
        have := (not_congr USize.lt_iff_toNat_lt).mp hj; omega
      simp [this]

/-- What a counter holds: the new-line bytes before its offset. -/
def LineCounter.Holds (a : ByteArray) (c : LineCounter) : Prop :=
  c.line = (a.data.toList.take c.offset.toNat).count 10

theorem LineCounter.holds_start (a : ByteArray) : LineCounter.Holds a {} := by
  simp [Holds]

/-- **Advancing keeps the count**: moved forward to `offset`, a counter holds the new-line bytes
before `offset`. -/
theorem LineCounter.advance_line {a : ByteArray} {c : LineCounter} (h : c.Holds a) {offset : USize}
    (hle : c.offset ≤ offset) : (c.advance a offset).Holds a := by
  unfold Holds advance at *
  simp only
  rw [countNewLines_eq, h]
  have hle := USize.le_iff_toNat_le.mp hle
  conv => rhs; rw [show offset.toNat = c.offset.toNat + (offset.toNat - c.offset.toNat) by omega,
    List.take_add, List.count_append]

/-! ## New-line bytes are new-line characters -/

theorem toNat_ofNat' (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by simp

/-- In UTF-8 the byte 10 is `'\n'`, and part of no other character. -/
theorem count_utf8EncodeChar (c : Char) :
    (String.utf8EncodeChar c).count 10 = if c = '\n' then 1 else 0 := by
  have ne : ∀ n : Nat, 128 ≤ n → n < 256 → UInt8.ofNat n ≠ 10 := by
    intro n h₁ h₂ e
    have := congrArg UInt8.toNat e
    rw [toNat_ofNat'] at this
    have h10 : (10 : UInt8).toNat = 10 := rfl
    omega
  by_cases hc : c = '\n'
  · subst hc; decide
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), List.count_eq_zero]
    unfold String.utf8EncodeChar
    dsimp only
    split
    · rename_i h
      simp only [List.mem_singleton]
      intro e
      apply hc
      have := congrArg UInt8.toNat e
      rw [toNat_ofNat'] at this
      have h10 : (10 : UInt8).toNat = 10 := rfl
      apply Char.ext
      apply UInt32.toNat_inj.mp
      show c.val.toNat = 10
      omega
    · split
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (e | e) <;> exact ne _ (by omega) (by omega) e.symm
      · split
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (e | e | e) <;> exact ne _ (by omega) (by omega) e.symm
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (e | e | e | e) <;> exact ne _ (by omega) (by omega) e.symm

/-- **A string's UTF-8 encoding has as many bytes 10 as the string has new-lines.** -/
theorem count_utf8Encode (l : List Char) : l.utf8Encode.data.toList.count 10 = l.count '\n' := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.utf8Encode_cons, List.utf8Encode_singleton]
    simp [ih, count_utf8EncodeChar, List.count_cons]
    split <;> simp_all <;> omega

/-- Trigraph sequences neither contain nor stand for a new-line. -/
theorem count_trigraphs (l : List Char) : (trigraphs l).count '\n' = l.count '\n' := by
  fun_induction trigraphs l with
  | case1 c w d h ih =>
    have hc : c ≠ '\n' := by rintro rfl; simp [trigraph?] at h
    have hd : d ≠ '\n' := by
      rintro rfl
      unfold trigraph? at h
      split at h <;> simp_all
    simp [ih, hc, hd]
  | case2 c w h ih => simp [List.count_cons, ih]
  | case3 c w h ih => simp [List.count_cons, ih]
  | case4 => rfl

/-! ## Before a position in the file -/

namespace Utf8.Cursor

variable {s : Source}

theorem utf8Encode_inj {l m : List Char} (h : l.utf8Encode = m.utf8Encode) : l = m := by
  have : String.ofList l = String.ofList m :=
    String.toByteArray_inj.mp (by rw [String.toByteArray_ofList, String.toByteArray_ofList, h])
  simpa using congrArg String.toList this

/-- The characters before a cursor: the file's bytes before its offset, decoded. -/
theorem before (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.utf8Encode = s.bytes.extract 0 c.pos.toNat := by
  let str := String.ofList (toList (start s))
  have hb : str.toByteArray = s.bytes := by simp [str, utf8Encode_toList_start]
  have hv : (String.Pos.Raw.mk c.pos.toNat).IsValid str := by
    rw [String.Pos.Raw.isValid_iff_isValidUTF8_extract_utf8ByteSize]
    refine ⟨?_, ?_⟩
    · simp [String.Pos.Raw.le_iff, ← String.size_toByteArray, hb, c.pos_le]
    · simpa [hb, ← String.size_toByteArray] using c.rest
  obtain ⟨-, hpre⟩ := String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mp hv
  rw [hb] at hpre
  obtain ⟨pre, hpre⟩ := hpre
  refine ⟨pre, utf8Encode_inj ?_, hpre.symm⟩
  rw [List.utf8Encode_append, ← hpre, utf8Encode_toList c, utf8Encode_toList_start]
  simp only
  rw [← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) c.pos_le]
  simp
/-- **Before any cursor, the characters read have as many new-lines as the bytes before its
offset have bytes 10.** With `count_trigraphs`, these are the new-lines phase 1 read. -/
theorem newLines (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.count '\n' = (s.bytes.data.toList.take c.pos.toNat).count 10 := by
  obtain ⟨pre, e, he⟩ := before c
  refine ⟨pre, e, ?_⟩
  rw [← count_utf8Encode, he]
  simp

end Utf8.Cursor

/-! ## Positions are places in the file -/

namespace Phase2

variable {s : Utf8.Source}

/-- **The characters at a position of phases 1 and 2 are the file's bytes from its byte offset on**,
decoded, with trigraph sequences replaced and lines spliced. -/
theorem toList_eq_bytes (p : Phase2 s) :
    ∃ m : List Char, m.utf8Encode = s.bytes.extract (byteOffset p).toNat s.bytes.size ∧
      toList p = splices (trigraphs m) :=
  ⟨toList p.inner.inner, Utf8.Cursor.utf8Encode_toList _, rfl⟩

/-- **The line of a position**: the characters decoded before it, with trigraph sequences replaced
(which changes no new-line), have as many new-lines as there are new-line bytes before its byte
offset, which is what `LineCounter` counts. -/
theorem newLines (p : Phase2 s) :
    ∃ pre : List Char, toList (Utf8.Cursor.start s) = pre ++ toList p.inner.inner ∧
      (trigraphs pre).count '\n' = (s.bytes.data.toList.take (byteOffset p).toNat).count 10 :=
  match Utf8.Cursor.newLines p.inner.inner with
  | ⟨pre, e, h⟩ => ⟨pre, e, (count_trigraphs pre).trans h⟩

end Phase2
