module

public import C17.Impl.Phases
public import C17.Proof.Utf8

@[expose] public section

/-! # Physical lines

**6.10.4p2**: the line number of a token is one more than the number of new-line characters read or
introduced in translation phase 1 before it. `LineCounter` counts new-line bytes from byte offsets;
this module proves the two agree. -/

open FiniteStream

/-! ## Counting bytes -/

theorem countNewLines_eq (a : ByteArray) (i j : USize) (n : Nat) :
    countNewLines a i j n = n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10 := by
  fun_induction countNewLines a i j n with
  | case1 i n h ih =>
    simp only [dite_eq_ite] at ih; rw [ih, USize.toNat_succ_of_lt_usize h.1]
    have hl : i.toNat < a.data.toList.length := by simpa using h.2
    have hj := USize.lt_iff_toNat_lt.mp h.1
    rw [List.drop_eq_getElem_cons hl, show j.toNat - i.toNat = (j.toNat - (i.toNat + 1)) + 1 by omega,
      List.take_succ_cons, List.count_cons]
    have : a.uget i h.2 = a.data.toList[i.toNat] := by simp [ByteArray.uget]
    split <;> simp_all <;> omega
  | case2 i n h =>
    if hj : i < j then simp [List.drop_eq_nil_of_le (show a.data.toList.length ≤ i.toNat by simp at h ⊢; exact h hj)]
    else simp [show j.toNat - i.toNat = 0 by have := (not_congr USize.lt_iff_toNat_lt).mp hj; omega]

def LineCounter.Holds (a : ByteArray) (c : LineCounter) : Prop :=
  c.line = (a.data.toList.take c.offset.toNat).count 10

theorem LineCounter.holds_start (a : ByteArray) : LineCounter.Holds a {} := by simp [Holds]

theorem LineCounter.advance_line {a : ByteArray} {c : LineCounter} (h : c.Holds a) {offset : USize}
    (hle : c.offset ≤ offset) : (c.advance a offset).Holds a := by
  unfold Holds advance at *; simp only; rw [countNewLines_eq, h]
  have := USize.le_iff_toNat_le.mp hle
  conv => rhs; rw [show offset.toNat = c.offset.toNat + (offset.toNat - c.offset.toNat) by omega, List.take_add, List.count_append]

/-! ## New-line bytes are new-line characters -/

theorem count_utf8EncodeChar (c : Char) :
    (String.utf8EncodeChar c).count 10 = if c = '\n' then 1 else 0 := by
  have ne : ∀ n : Nat, 128 ≤ n → n < 256 → UInt8.ofNat n ≠ 10 := fun n h₁ h₂ e => by
    have := congrArg UInt8.toNat e; simp at this; omega
  if hc : c = '\n' then subst hc; decide
  else
    rw [ite_eq_right_iff.mpr fun h => absurd h hc, List.count_eq_zero]
    unfold String.utf8EncodeChar; dsimp only
    split
    · intro h; simp only [List.mem_singleton] at h; apply hc
      have := congrArg UInt8.toNat h; simp at this
      exact Char.ext (UInt32.toNat_inj.mp (show c.val.toNat = 10 by dsimp only [Char.toNat] at this; omega))
    · split
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (e | e) <;> exact ne _ (by omega) (by omega) e.symm
      · split
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (e | e | e) <;> exact ne _ (by omega) (by omega) e.symm
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (e | e | e | e) <;> exact ne _ (by omega) (by omega) e.symm

theorem count_utf8Encode : ∀ l : List Char, l.utf8Encode.data.toList.count 10 = l.count '\n'
  | [] => by simp
  | c :: l => by
    rw [List.utf8Encode_cons, List.utf8Encode_singleton]
    simp [count_utf8Encode l, count_utf8EncodeChar, List.count_cons, Nat.add_comm]

theorem count_trigraphs (l : List Char) : (trigraphs l).count '\n' = l.count '\n' := by
  fun_induction trigraphs l with
  | case1 c w d h ih =>
    have hc : c ≠ '\n' := fun e => by subst e; simp [trigraph?] at h
    have hd : d ≠ '\n' := fun e => by subst e; unfold trigraph? at h; split at h <;> simp_all
    simp [ih, hc, hd]
  | case2 _ _ _ ih | case3 _ _ _ ih => simp [List.count_cons, ih]
  | case4 => rfl

/-! ## Before a position in the file -/

namespace Utf8.Cursor

variable {s : Source}

theorem utf8Encode_inj {l m : List Char} (h : l.utf8Encode = m.utf8Encode) : l = m :=
  String.ofList_inj.mp (String.toByteArray_inj.mp (String.toByteArray_ofList.trans (h.trans String.toByteArray_ofList.symm)))

theorem before (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧ pre.utf8Encode = s.bytes.extract 0 c.pos.toNat := by
  let str := String.ofList (toList (start s))
  have hb : str.toByteArray = s.bytes := by simp [str, utf8Encode_toList_start]
  have hv : (String.Pos.Raw.mk c.pos.toNat).IsValid str :=
    String.Pos.Raw.isValid_iff_isValidUTF8_extract_utf8ByteSize.mpr
      ⟨by simp [String.Pos.Raw.le_iff, ← String.size_toByteArray, hb, c.pos_le], by simpa [hb, ← String.size_toByteArray] using c.rest⟩
  obtain ⟨-, pre, hpre⟩ := String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mp hv
  rw [hb] at hpre
  refine ⟨pre, utf8Encode_inj ?_, hpre.symm⟩
  rw [List.utf8Encode_append, ← hpre, utf8Encode_toList c, utf8Encode_toList_start]
  simp only; rw [← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) c.pos_le]; simp

theorem newLines (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.count '\n' = (s.bytes.data.toList.take c.pos.toNat).count 10 :=
  match before c with | ⟨pre, e, he⟩ => ⟨pre, e, by rw [← count_utf8Encode, he]; simp⟩

end Utf8.Cursor

/-! ## Positions are places in the file -/

namespace Phase2

variable {s : Utf8.Source}

theorem toList_eq_bytes (p : Phase2 s) :
    ∃ m : List Char, m.utf8Encode = s.bytes.extract (byteOffset p).toNat s.bytes.size ∧ toList p = splices (trigraphs m) :=
  ⟨toList p.inner.inner, Utf8.Cursor.utf8Encode_toList _, rfl⟩

theorem newLines (p : Phase2 s) :
    ∃ pre : List Char, toList (Utf8.Cursor.start s) = pre ++ toList p.inner.inner ∧
      (trigraphs pre).count '\n' = (s.bytes.data.toList.take (byteOffset p).toNat).count 10 :=
  match Utf8.Cursor.newLines p.inner.inner with | ⟨pre, e, h⟩ => ⟨pre, e, (count_trigraphs pre).trans h⟩

end Phase2
