module

public import C17.Impl.Phases
import all C17.Impl.NewLines
import C17.Proof.Utf8
public import C17.Impl.NewLines
import C17.Theory.Phases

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

namespace countNewLines

/-- A byte counts one more, while the count fits. -/
theorem toNat_add_toUInt8 {n : UInt8} (h : n.toNat < 255) (b : Bool) : (n + b.toUInt8).toNat = n.toNat + b.toNat := by
  cases b <;> simp [UInt8.toNat_add, Bool.toUInt8] <;> omega

theorem foldl_eq : ∀ {l : List UInt8} {n : UInt8}, n.toNat + l.length < 256 →
    (l.foldl (fun n b => n + (b == 10).toUInt8) n).toNat = n.toNat + l.count 10
  | [], _, _ => rfl
  | b :: l, n, h =>
    have h : n.toNat + (l.length + 1) < 256 := h
    have e := toNat_add_toUInt8 (n := n) (by omega) (b == 10)
    have := (b == 10).toNat_le
    calc (l.foldl _ (n + (b == 10).toUInt8)).toNat
     _ = (n + (b == 10).toUInt8).toNat + l.count 10 := foldl_eq (by omega)
     _ = n.toNat + (b :: l).count 10 := by
      rw [e, List.count_cons, Nat.add_assoc, Nat.add_comm _ (l.count 10)]
      cases b == 10 <;> rfl

open ByteArray (block)

theorem go_eq {a : ByteArray} {j : USize} (hj : j ≤ a.usize) (i : USize) (n : Nat) :
    go a hj i n = n + (a.block i.toNat j.toNat).count 10 := by
  rw [go]
  split
  next hi =>
    match ByteArray.blockEnd i j hi with
    | ⟨k, hk⟩ =>
    have h₁ := USize.lt_iff_toNat_lt.mp hk.left
    have h₂ := USize.le_iff_toNat_le.mp hk.right.left
    have hl : (a.block i.toNat k.toNat).length ≤ k.toNat - i.toNat := List.length_take_le ..
    have e : a.block i.toNat j.toNat = a.block i.toNat k.toNat ++ a.block k.toNat j.toNat := by
      rw [block, show j.toNat - i.toNat = (k.toNat - i.toNat) + (j.toNat - k.toNat) by omega,
        List.take_add, List.drop_drop, show i.toNat + (k.toNat - i.toNat) = k.toNat by omega]
      rfl
    show go a hj k _ = _
    rw [go_eq hj, ByteArray.foldBlock_eq, foldl_eq (by simpa using by omega), e, List.count_append, Nat.add_assoc]
    simp
  next hi => simp [ByteArray.block_of_le (Nat.le_of_not_lt $ hi ∘ USize.lt_iff_toNat_lt.mpr)]
termination_by j.toNat - i.toNat
decreasing_by omega

end countNewLines

/-- **`countNewLines` counts the bytes 10** from offset `i` up to `j`, onto `n`. -/
public
theorem countNewLines_eq {a : ByteArray} (hs : a.size < USize.size) (i j : USize) (n : Nat) :
    countNewLines a i j n = n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10 := by
  rw [countNewLines]
  split
  next h => exact countNewLines.go_eq h i n
  next h =>
    have h := USize.lt_iff_toNat_lt.mp (USize.not_le.mp h)
    rw [ByteArray.toNat_usize_of_lt hs] at h
    rw [countNewLines.go_eq, ByteArray.toNat_usize_of_lt hs, ByteArray.block, List.take_of_length_le (by simp),
      List.take_of_length_le (by simp; omega)]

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
theorem LineCounter.advance_line {a : ByteArray} (hs : a.size < USize.size) {c : LineCounter} (h : c.Holds a) {offset : USize}
    (hle : c.offset ≤ offset) : (c.advance a offset).Holds a :=
  let l := a.data.toList
  calc countNewLines a c.offset offset c.line
   _ = c.line + ((l.drop c.offset.toNat).take (offset.toNat - c.offset.toNat)).count 10 :=
    countNewLines_eq hs c.offset offset c.line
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
  unfold trigraph? at h; split at h <;> cases h <;> decide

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
  let ⟨_, pre, hpre⟩ := String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mp hv
  have hpre : s.bytes.extract 0 c.pos.toNat = pre.utf8Encode := hb ▸ hpre
  have :=
    calc (toList (start s)).utf8Encode
     _ = s.bytes := hb₀
     _ = s.bytes.extract 0 s.bytes.size := ByteArray.extract_zero_size.symm
     _ = s.bytes.extract 0 c.pos.toNat ++ s.bytes.extract c.pos.toNat s.bytes.size :=
      ByteArray.extract_eq_extract_append_extract c.pos.toNat (Nat.zero_le _) c.pos_le
     _ = pre.utf8Encode ++ (toList c).utf8Encode := congr (congrArg HAppend.hAppend hpre) (utf8Encode_toList c).symm
     _ = (pre ++ toList c).utf8Encode := (List.utf8Encode_append ..).symm
  ⟨pre, utf8Encode_inj this, hpre.symm⟩

/-- **Before any cursor, the characters read have as many new-lines as the bytes before its
offset have bytes 10.** With `count_trigraphs`, these are the new-lines phase 1 read. -/
public
theorem newLines (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.count '\n' = (s.bytes.data.toList.take c.pos.toNat).count 10 :=
  let ⟨pre, e, he⟩ := before c
  ⟨pre, e, (count_utf8Encode pre).symm.trans $ (congrArg (·.data.toList.count 10) he).trans (by simp)⟩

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
  let ⟨pre, e, h⟩ := Utf8.Cursor.newLines p.inner.inner
  ⟨pre, e, (count_trigraphs pre).trans h⟩

end Phase2
