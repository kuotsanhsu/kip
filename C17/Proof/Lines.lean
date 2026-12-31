module

public import C17.Impl.Phases
import C17.Proof.Utf8

/-! # Physical lines

**6.10.4p2**: the line number of a token is one more than the number of new-line characters read
or introduced in translation phase 1 before it. `LineCounter` counts new-line bytes instead, from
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

/-- **`countNewLines` counts the bytes 10** from offset `i` up to `j`, onto `n`. -/
public
theorem countNewLines_eq (a : ByteArray) (i j : USize) (n : Nat) :
    countNewLines a i j n =
      n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10 :=
  countNewLines.induct a j (motive := fun i n => countNewLines a i j n =
      n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10)
    (fun i n h ih =>
      have hl : i.toNat < a.data.toList.length := by simpa using h.right
      have hs := USize.toNat_succ_of_lt_usize h.left
      have hj := USize.lt_iff_toNat_lt.mp h.left
      have hk : j.toNat - (i.toNat + 1) + 1 = j.toNat - i.toNat := by omega
      have hu : a.uget i h.right = a.data.toList[i.toNat] := by simp [ByteArray.uget]
      have e : (a.data.toList.drop i.toNat).take (j.toNat - i.toNat) = a.data.toList[i.toNat] ::
          (a.data.toList.drop (i.toNat + 1)).take (j.toNat - (i.toNat + 1)) :=
        Eq.subst (motive := fun k => (a.data.toList.drop i.toNat).take k = _) hk
          (congrArg (List.take _) (List.drop_eq_getElem_cons hl))
      calc countNewLines a i j n
       _ = countNewLines a (i + 1) j (if _ : a.uget i h.right = 10 then n + 1 else n) :=
        (countNewLines.eq_1 a i j n).trans (dite_eq_left h)
       _ = (if _ : a.uget i h.right = 10 then n + 1 else n) +
          ((a.data.toList.drop (i + 1).toNat).take (j.toNat - (i + 1).toNat)).count 10 := ih
       _ = n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10 := by
        rw [hs, e, List.count_cons, hu]
        by_cases hx : a.data.toList[i.toNat] = 10
        · rw [dite_eq_left hx, ite_eq_left (beq_iff_eq.mpr hx)]
          exact (Nat.add_right_comm n 1 _).trans (Nat.add_assoc ..)
        · rw [dite_eq_right hx, ite_eq_right (mt beq_iff_eq.mp hx)]; rfl)
    (fun i n h =>
      have h' : j.toNat ≤ i.toNat ∨ a.size ≤ i.toNat :=
        if hj : i < j then .inr (Nat.le_of_not_lt fun hlt => h ⟨hj, hlt⟩)
        else .inl $ Nat.le_of_not_lt $ hj ∘ USize.lt_iff_toNat_lt.mpr
      calc countNewLines a i j n
       _ = n := (countNewLines.eq_1 a i j n).trans (dite_eq_right h)
       _ = n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10 := match h' with
        | .inl hj => by simp [Nat.sub_eq_zero_of_le hj]
        | .inr hs => by
          simp [List.drop_eq_nil_of_le
            (Eq.subst (motive := (· ≤ i.toNat)) Array.length_toList.symm hs)])
    i n

/-- What a counter holds: the new-line bytes before its offset. -/
public
def LineCounter.Holds (a : ByteArray) (c : LineCounter) : Prop :=
  c.line = (a.data.toList.take c.offset.toNat).count 10

/-- A counter at the start holds. -/
public
theorem LineCounter.holds_start (a : ByteArray) : LineCounter.Holds a {} := by simp [Holds]

/-- **Advancing keeps the count**: moved forward to `offset`, a counter holds the new-line bytes
before `offset`. -/
public
theorem LineCounter.advance_line {a : ByteArray} {c : LineCounter} (h : c.Holds a) {offset : USize}
    (hle : c.offset ≤ offset) : (c.advance a offset).Holds a :=
  let l := a.data.toList
  calc countNewLines a c.offset offset c.line
   _ = c.line + ((l.drop c.offset.toNat).take (offset.toNat - c.offset.toNat)).count 10 :=
    countNewLines_eq a c.offset offset c.line
   _ = (l.take c.offset.toNat).count 10 + ((l.drop c.offset.toNat).take (offset.toNat - c.offset.toNat)).count 10 :=
    congrArg (· + _) h
   _ = (l.take c.offset.toNat ++ (l.drop c.offset.toNat).take (offset.toNat - c.offset.toNat)).count 10 :=
    (List.count_append ..).symm
   _ = (l.take (c.offset.toNat + (offset.toNat - c.offset.toNat))).count 10 :=
    congrArg (List.count 10) (List.take_add ..).symm
   _ = (l.take offset.toNat).count 10 :=
    congrArg (fun k => (l.take k).count 10) (Nat.add_sub_cancel' (USize.le_iff_toNat_le.mp hle))

/-! ## New-line bytes are new-line characters -/

/-- A byte `UInt8.ofNat n` is 10 only if `n` is, modulo 256. -/
theorem mod_of_ofNat_eq_ten {n : Nat} (e : UInt8.ofNat n = 10) : n % 256 = 10 :=
  (UInt8.toNat_ofNat ..).symm.trans (congrArg UInt8.toNat e)

theorem eq_nl_of_toNat {c : Char} (h : c.val.toNat = 10) : c = '\n' :=
  Char.ext (UInt32.toNat_inj.mp h)

/-- In UTF-8 the byte 10 is `'\n'`, and part of no other character. -/
public
theorem count_utf8EncodeChar (c : Char) :
    (String.utf8EncodeChar c).count 10 = if c = '\n' then 1 else 0 := by
  grind [String.utf8EncodeChar, mod_of_ofNat_eq_ten, eq_nl_of_toNat]

/-- **A string's UTF-8 encoding has as many bytes 10 as the string has new-lines.** -/
public
theorem count_utf8Encode : ∀ l : List Char, l.utf8Encode.data.toList.count 10 = l.count '\n'
  | [] => by simp
  | c :: l =>
    have ih := count_utf8Encode l
    calc (c :: l).utf8Encode.data.toList.count 10
     _ = ([c].utf8Encode ++ l.utf8Encode).data.toList.count 10 :=
      congrArg (fun b : ByteArray => b.data.toList.count 10) List.utf8Encode_cons
     _ = ((String.utf8EncodeChar c).toByteArray ++ l.utf8Encode).data.toList.count 10 :=
      congrArg (fun b : ByteArray => (b ++ l.utf8Encode).data.toList.count 10) List.utf8Encode_singleton
     _ = (c :: l).count '\n' := by simp [ih, count_utf8EncodeChar, List.count_cons, Nat.add_comm]

/-- A trigraph sequence neither ends in nor stands for a new-line. -/
theorem trigraph?_ne_nl {c d : Char} (h : trigraph? c = some d) : c ≠ '\n' ∧ d ≠ '\n' := by
  unfold trigraph? at h; split at h <;> first | (cases h; decide) | cases h

/-- Trigraph sequences neither contain nor stand for a new-line. -/
public
theorem count_trigraphs (l : List Char) : (trigraphs l).count '\n' = l.count '\n' :=
  trigraphs.induct (motive := fun l => (trigraphs l).count '\n' = l.count '\n')
    (fun c w d h ih =>
      have hcd := trigraph?_ne_nl h
      by simp [trigraphs_qq_of_some h, ih, hcd.left, hcd.right])
    (fun _ _ h ih => by simp [trigraphs_qq_of_none h, ih, List.count_cons])
    (fun c w h ih => by simp [trigraphs.eq_2 c w h, ih, List.count_cons])
    (congrArg (List.count '\n') trigraphs_nil) l

/-! ## Before a position in the file -/

namespace Utf8.Cursor

variable {s : Source}

/-- UTF-8 encoding is one-to-one. -/
public
theorem utf8Encode_inj {l m : List Char} (h : l.utf8Encode = m.utf8Encode) : l = m :=
  String.ofList_inj.mp $ String.toByteArray_inj.mp $
    calc (String.ofList l).toByteArray
     _ = l.utf8Encode := String.toByteArray_ofList
     _ = m.utf8Encode := h
     _ = (String.ofList m).toByteArray := String.toByteArray_ofList.symm

/-- The characters before a cursor: the file's bytes before its offset, decoded. -/
public
theorem before (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.utf8Encode = s.bytes.extract 0 c.pos.toNat :=
  have hb₀ : (toList (start s)).utf8Encode = s.bytes := utf8Encode_toList_start s
  have hb : (String.ofList (toList (start s))).toByteArray = s.bytes :=
    String.toByteArray_ofList.trans hb₀
  have hv : (String.Pos.Raw.mk c.pos.toNat).IsValid (String.ofList (toList (start s))) :=
    String.Pos.Raw.isValid_iff_isValidUTF8_extract_utf8ByteSize.mpr
      ⟨by simp [String.Pos.Raw.le_iff, ← String.size_toByteArray, hb₀, c.pos_le],
        by simpa [hb₀, ← String.size_toByteArray] using c.rest⟩
  match String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mp hv with
  | ⟨_, pre, hpre⟩ =>
    have hpre : s.bytes.extract 0 c.pos.toNat = pre.utf8Encode :=
      Eq.subst (motive := fun b : ByteArray => b.extract 0 c.pos.toNat = pre.utf8Encode) hb hpre
    ⟨pre, utf8Encode_inj $
      calc (toList (start s)).utf8Encode
       _ = s.bytes := utf8Encode_toList_start s
       _ = s.bytes.extract 0 s.bytes.size := ByteArray.extract_zero_size.symm
       _ = s.bytes.extract 0 c.pos.toNat ++ s.bytes.extract c.pos.toNat s.bytes.size :=
        ByteArray.extract_eq_extract_append_extract c.pos.toNat (Nat.zero_le _) c.pos_le
       _ = pre.utf8Encode ++ (toList c).utf8Encode :=
        congr (congrArg HAppend.hAppend hpre) (utf8Encode_toList c).symm
       _ = (pre ++ toList c).utf8Encode := (List.utf8Encode_append ..).symm,
      hpre.symm⟩

/-- **Before any cursor, the characters read have as many new-lines as the bytes before its
offset have bytes 10.** With `count_trigraphs`, these are the new-lines phase 1 read. -/
public
theorem newLines (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.count '\n' = (s.bytes.data.toList.take c.pos.toNat).count 10 :=
  match before c with
  | ⟨pre, e, he⟩ => ⟨pre, e, (count_utf8Encode pre).symm.trans
      (Eq.subst (motive := fun b : ByteArray =>
          b.data.toList.count 10 = (s.bytes.data.toList.take c.pos.toNat).count 10)
        he.symm (by simp))⟩

end Utf8.Cursor

/-! ## Positions are places in the file -/

namespace Phase2

variable {s : Utf8.Source}

/-- **The characters at a position of phases 1 and 2 are the file's bytes from its byte offset on**,
decoded, with trigraph sequences replaced and lines spliced. -/
public
theorem toList_eq_bytes (p : Phase2 s) :
    ∃ m : List Char, m.utf8Encode = s.bytes.extract (byteOffset p).toNat s.bytes.size ∧
      toList p = splices (trigraphs m) :=
  ⟨toList p.inner.inner, Utf8.Cursor.utf8Encode_toList _, rfl⟩

/-- **The line of a position**: the characters decoded before it, with trigraph sequences replaced
(which changes no new-line), have as many new-lines as there are new-line bytes before its byte
offset, which is what `LineCounter` counts. -/
public
theorem newLines (p : Phase2 s) :
    ∃ pre : List Char, toList (Utf8.Cursor.start s) = pre ++ toList p.inner.inner ∧
      (trigraphs pre).count '\n' = (s.bytes.data.toList.take (byteOffset p).toNat).count 10 :=
  match Utf8.Cursor.newLines p.inner.inner with
  | ⟨pre, e, h⟩ => ⟨pre, e, (count_trigraphs pre).trans h⟩

end Phase2
