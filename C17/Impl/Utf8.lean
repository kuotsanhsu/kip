module

public import C17.Impl.Blocks
public import C17.Impl.FiniteStream
import Std.WP

/-! # UTF-8 source files

**ID 5.1.1.2p1, phase 1** `Behavior.sourceCharacters`: the bytes of a source file are read as
UTF-8, one Unicode scalar value per source character. **Policy: stop immediately.** Ill-formed UTF-8
stops translation, before any character is produced, at the first byte where no character can be
decoded; nothing is replaced or skipped.

The specification is core Lean's: `ByteArray.IsValidUTF8 b` says `b = m.utf8Encode` for some list
`m` of characters, and `ByteArray.utf8DecodeChar? b i` decodes the character starting at byte `i`.
On top of it, in refinements that `@[csimp]` lets the compiler swap in:

1. `firstError?` finds the first failure with core's decoder and `Nat` indices; `validate` and
   `Source.check` turn its result into an error or a validated `Source`.
2. `firstErrorFast` scans with `USize` indices, skips blocks of ASCII bytes whole
   (`ByteArray.foldBlock`), and decodes no ASCII byte of the others.
3. `Cursor` reads a validated `Source` as a stream of characters; its `next?` cannot fail, and
   `nextFast?` decodes ASCII inline.

The cursor's characters, encoded again, are exactly the bytes it has left
(`Cursor.utf8Encode_toList`), so every theorem about lexing the stream is a theorem about the
file's characters. -/

open ByteArray (IsValidUTF8)

namespace Utf8

/-- Why the bytes are not a source file. -/
public
inductive Error where
  /-- No character can be decoded at byte `offset`, although all bytes before it decode. -/
  | malformed (offset : Nat)
  /-- The file is too large to index with `USize` (impossible for a file in memory). -/
  | tooLarge

/-! ## Decoding one character -/

open ByteArray.utf8DecodeChar? in
/-- An ASCII byte is a whole character. -/
theorem parseFirstByte_of_lt {b : UInt8} (hb : b < 0x80) : parseFirstByte b = .done :=
  have h : b &&& 0x80 = 0 := UInt8.ofNat_toNat (x := b) ▸
    (by decide +kernel : ∀ n : Fin 128, (.ofNat n &&& 0x80 : UInt8) = 0) ⟨b.toNat, UInt8.lt_iff_toNat_lt.mp hb⟩
  by simp [parseFirstByte, h]

/-- An ASCII byte decodes to itself. -/
public
theorem utf8DecodeChar?_of_lt {a : ByteArray} {i : Nat} (h : i < a.size) (hb : a[i] < 0x80) :
    a.utf8DecodeChar? i = some (Char.ofUInt8 a[i]) := by
  rw [ByteArray.utf8DecodeChar?, dite_eq_left h]
  split <;> rename_i e <;> rw [parseFirstByte_of_lt hb] at e <;> first | rfl | cases e

/-- An ASCII character takes one byte. -/
public
theorem utf8Size_ofUInt8 {b : UInt8} (hb : b < 0x80) : (Char.ofUInt8 b).utf8Size = 1 :=
  Char.utf8Size_eq_one_iff.mpr $ UInt32.le_iff_toNat_le.mpr $
    Nat.le_of_lt_succ (UInt8.lt_iff_toNat_lt.mp hb)

/-- Within an array small enough, adding to an index does not wrap. -/
public
theorem toNat_add_of_le {a : ByteArray} (hs : a.size < USize.size) {i : USize} {n : Nat}
    (h : i.toNat + n ≤ a.size) : (i + n.toUSize).toNat = i.toNat + n :=
  USize.toNat_add_of_lt (Nat.lt_of_le_of_lt h hs)

public
theorem toNat_succ_of_lt {a : ByteArray} (hs : a.size < USize.size) {i : USize}
    (h : i.toNat < a.size) : (i + 1).toNat = i.toNat + 1 :=
  USize.toNat_succ_of_lt (Nat.lt_of_le_of_lt h hs)

/-- Whether more than `n` bytes are left from `i` on, without adding to `i`, which could wrap. -/
theorem lt_sub_iff {a : ByteArray} (hs : a.size < USize.size) {i : USize} (h : i < a.usize) {n : Nat} (hn : n < 4) :
    n.toUSize < a.usize - i ↔ i.toNat + n < a.size :=
  have e : (a.usize - i).toNat = a.size - i.toNat :=
    (USize.toNat_sub_of_le _ _ $ USize.le_of_lt h).trans (congrArg (· - _) (ByteArray.toNat_usize_of_lt hs))
  have en : n.toUSize.toNat = n := USize.toNat_ofNat_of_lt_32 (Nat.lt_trans hn (by decide))
  USize.lt_iff_toNat_lt.trans $ by omega

/-- The byte `n` after `i`. -/
@[inline]
def byte (a : ByteArray) (hs : a.size < USize.size) (i : USize) (n : Nat) (h : i.toNat + n < a.size) : UInt8 :=
  a.uget (i + n.toUSize) (toNat_add_of_le hs (Nat.le_of_lt h) ▸ h)

theorem byte_eq {a hs i n h} : byte a hs i n h = a[i.toNat + n] := by
  show a[(i + n.toUSize).toNat]'_ = _
  simp only [toNat_add_of_le hs (Nat.le_of_lt h)]

open ByteArray.utf8DecodeChar? in
/-- `ByteArray.utf8DecodeChar?` with `USize` indices. -/
@[inline]
def decode? (a : ByteArray) (hs : a.size < USize.size) (i : USize) : Option Char :=
  if h : i < a.usize then
    let byte := byte a hs i
    let b := a.uget i ((ByteArray.lt_usize_iff hs).mp h)
    match hb : parseFirstByte b with
    | .invalid => none
    | .done => assemble₁ b hb
    | .oneMore =>
      if h₁ : Nat.toUSize 1 < a.usize - i then assemble₂ b (byte 1 $ (lt_sub_iff hs h (by decide)).mp h₁) else none
    | .twoMore =>
      if h₂ : Nat.toUSize 2 < a.usize - i then
        have h₂ := (lt_sub_iff hs h (by decide)).mp h₂
        assemble₃ b (byte 1 $ by omega) (byte 2 h₂)
      else none
    | .threeMore =>
      if h₃ : Nat.toUSize 3 < a.usize - i then
        have h₃ := (lt_sub_iff hs h (by decide)).mp h₃
        assemble₄ b (byte 1 $ by omega) (byte 2 $ by omega) (byte 3 h₃)
      else none
  else none

theorem decode?_eq {a : ByteArray} (hs : a.size < USize.size) (i : USize) :
    decode? a hs i = a.utf8DecodeChar? i.toNat := by
  rw [decode?, ByteArray.utf8DecodeChar?]
  if h : i < a.usize then
    have h' := (ByteArray.lt_usize_iff hs).mp h
    rw [dite_eq_left h, dite_eq_left h']
    simp only [byte_eq, lt_sub_iff hs h (by decide : 1 < 4), lt_sub_iff hs h (by decide : 2 < 4),
      lt_sub_iff hs h (by decide : 3 < 4)]
    rfl
  else
    rw [dite_eq_right h, dite_eq_right (h ∘ (ByteArray.lt_usize_iff hs).mpr)]

/-- A decoded character's bytes are its encoding. -/
public
theorem extract_of_decode {a : ByteArray} {i : Nat} {c : Char}
    (hd : a.utf8DecodeChar? i = some c) : a.extract i (i + c.utf8Size) = [c].utf8Encode :=
  have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  have hs := String.toByteArray_utf8EncodeChar_of_utf8DecodeChar?_eq_some
    (ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract.symm.trans hd)
  calc a.extract i (i + c.utf8Size)
   _ = (a.extract i a.size).extract 0 c.utf8Size := by simp [ByteArray.extract_extract, Nat.min_eq_left hle]
   _ = (String.utf8EncodeChar c).toByteArray := hs.symm
   _ = [c].utf8Encode := List.utf8Encode_singleton.symm

/-- After a decoded character, the bytes before it still decode. -/
theorem valid_extract_step {a : ByteArray} {i : Nat} {c : Char} (hv : (a.extract 0 i).IsValidUTF8)
    (hd : a.utf8DecodeChar? i = some c) : (a.extract 0 (i + c.utf8Size)).IsValidUTF8 :=
  ByteArray.extract_eq_extract_append_extract i i.zero_le (Nat.le_add_right ..) ▸
    extract_of_decode hd ▸ hv.append ByteArray.isValidUTF8_utf8Encode

/-- A valid nonempty rest starts with a character, and what follows it is valid. -/
public
theorem decode_of_valid {a : ByteArray} {i : Nat} (hv : (a.extract i a.size).IsValidUTF8)
    (hi : i < a.size) : ∃ c, a.utf8DecodeChar? i = some c ∧
      (a.extract (i + c.utf8Size) a.size).IsValidUTF8 :=
  match hv with
  | ⟨[], hm⟩ => absurd (congrArg ByteArray.size hm) (by simp [ByteArray.size_extract, Nat.sub_eq_zero_iff_le, hi])
  | ⟨c :: l, hm⟩ =>
    have hd : a.utf8DecodeChar? i = some c :=
      calc a.utf8DecodeChar? i
       _ = (a.extract i a.size).utf8DecodeChar? 0 := ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract
       _ = (c :: l).utf8Encode.utf8DecodeChar? 0 := congrArg (·.utf8DecodeChar? 0) hm
       _ = some c := List.utf8DecodeChar?_utf8Encode_cons ..
    have e :=
      calc a.extract i a.size
       _ = a.extract i (i + c.utf8Size) ++ a.extract (i + c.utf8Size) a.size :=
        have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
        ByteArray.extract_eq_extract_append_extract _ (Nat.le_add_right ..) hle
       _ = [c].utf8Encode ++ a.extract (i + c.utf8Size) a.size := congrArg (· ++ _) (extract_of_decode hd)
    ⟨c, hd, ByteArray.isValidUTF8_utf8Encode_singleton_append_iff.mp (e ▸ hv)⟩

/-! ## Finding the first error: the model -/

/-- The offset of the first byte at which decoding fails, if any. -/
public
def firstError? (a : ByteArray) : Option Nat := go a 0 (Nat.zero_le _)
where
  go (a : ByteArray) (i : Nat) (_hi : i ≤ a.size) : Option Nat :=
    if i < a.size then
      (a.utf8DecodeChar? i).casesEq (fun _ => some i) fun c hd =>
        go a (i + c.utf8Size) (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)
    else none
  termination_by a.size - i
  decreasing_by grind [Char.utf8Size_pos]

section
variable {a : ByteArray} {i : Nat} {hi : i ≤ a.size}

theorem go_of_none (hlt : i < a.size) (hd : a.utf8DecodeChar? i = none) :
    firstError?.go a i hi = some i :=
  calc firstError?.go a i hi
   _ = if i < a.size then _ else _ := firstError?.go.eq_1 a i hi
   _ = (a.utf8DecodeChar? i).casesEq _ _ := ite_eq_left hlt
   _ = some i := Option.casesEq_none hd

theorem go_of_some {c : Char} (hlt : i < a.size) (hd : a.utf8DecodeChar? i = some c) :
    firstError?.go a i hi =
      firstError?.go a (i + c.utf8Size) (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd) :=
  calc firstError?.go a i hi
   _ = if i < a.size then _ else _ := firstError?.go.eq_1 a i hi
   _ = (a.utf8DecodeChar? i).casesEq _ _ := ite_eq_left hlt
   _ = firstError?.go a (i + c.utf8Size) _ := Option.casesEq_some hd

theorem go_of_ge (h : ¬i < a.size) : firstError?.go a i hi = none :=
  (firstError?.go.eq_1 a i hi).trans (ite_eq_right h)

/-- The bound is a proof: only the offset matters. -/
theorem go_congr {j : Nat} {hj : j ≤ a.size} (e : i = j) :
    firstError?.go a i hi = firstError?.go a j hj :=
  match j, e with | _, rfl => rfl

end

/-- The model finds no error exactly on valid UTF-8 from `i` on. -/
theorem go_eq_none_iff {a : ByteArray} {i : Nat} {hi : i ≤ a.size} :
    firstError?.go a i hi = none ↔ (a.extract i a.size).IsValidUTF8 :=
  firstError?.go.induct a (motive := fun i hi => firstError?.go a i hi = none ↔ (a.extract i a.size).IsValidUTF8)
    (fun i _ h ih => match hd : a.utf8DecodeChar? i with
      | none => {
        mp h' := nomatch (go_of_none h hd).symm.trans h'
        mpr hv := let ⟨_, hc, _⟩ := decode_of_valid hv h; nomatch hd.symm.trans hc
      }
      | some c => {
        mp h' := ByteArray.extract_eq_extract_append_extract _ (Nat.le_add_right ..)
            (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd) ▸ extract_of_decode hd ▸
          ByteArray.isValidUTF8_utf8Encode.append ((ih c hd).mp $ (go_of_some h hd).symm.trans h')
        mpr hv := let ⟨_, hc, hv⟩ := decode_of_valid hv h
          (go_of_some h hd).trans $ (ih c hd).mpr $ Option.some.inj (hc.symm.trans hd) ▸ hv
      })
    (fun _ _ h => {
      mp _ :=
        have := ByteArray.extract_eq_empty_iff.mpr $ trans (Nat.min_le_left ..) (Nat.le_of_not_lt h)
        this ▸ ByteArray.isValidUTF8_empty
      mpr _ := go_of_ge h
    })
    i hi

/-- Where the model finds an error, the bytes before it decode and no character starts there. -/
theorem go_eq_some {a : ByteArray} {i : Nat} {hi : i ≤ a.size} {j : Nat} :
    (a.extract 0 i).IsValidUTF8 → firstError?.go a i hi = some j →
      j < a.size ∧ (a.extract 0 j).IsValidUTF8 ∧ a.utf8DecodeChar? j = none :=
  firstError?.go.induct a (motive := fun i hi => (a.extract 0 i).IsValidUTF8 → firstError?.go a i hi = some j →
      j < a.size ∧ (a.extract 0 j).IsValidUTF8 ∧ a.utf8DecodeChar? j = none)
    (fun i _ hlt ih hv h => match hd : a.utf8DecodeChar? i with
      | none => Option.some.inj ((go_of_none hlt hd).symm.trans h) ▸ ⟨hlt, hv, hd⟩
      | some c => ih c hd (valid_extract_step hv hd) ((go_of_some hlt hd).symm.trans h))
    (fun _ _ hlt _ h => nomatch (go_of_ge hlt).symm.trans h)
    i hi

/-- **The model's contract.** No error: the bytes are valid UTF-8. -/
theorem firstError?_eq_none_iff {a : ByteArray} : firstError? a = none ↔ a.IsValidUTF8 :=
  go_eq_none_iff.trans (iff_of_eq (congrArg ByteArray.IsValidUTF8 ByteArray.extract_zero_size))

/-- **The model's contract.** An error at `j`: the bytes before `j` are valid UTF-8, and no
character starts at `j`. -/
theorem firstError?_eq_some {a : ByteArray} {j : Nat} (h : firstError? a = some j) :
    j < a.size ∧ (a.extract 0 j).IsValidUTF8 ∧ a.utf8DecodeChar? j = none :=
  go_eq_some (by simp [ByteArray.isValidUTF8_empty]) h

/-! ## Finding the first error: the refinement -/

/-- The bytes of an array or-ed together are ASCII if all of them are. -/
theorem lt_of_foldl_or_lt : ∀ {l : List UInt8} {n : UInt8},
    l.foldl (· ||| ·) n < 0x80 → n < 0x80 ∧ ∀ b ∈ l, b < 0x80
  | [], _, h => ⟨h, nofun⟩
  | b :: l, n, h =>
    have ⟨h, hl⟩ := lt_of_foldl_or_lt (l := l) h
    have h : (n ||| b).toNat < 128 := UInt8.lt_iff_toNat_lt.mp h
    have hn : n < 0x80 := UInt8.lt_iff_toNat_lt.mpr $ Nat.lt_of_le_of_lt Nat.left_le_or $ UInt8.toNat_or n b ▸ h
    have hb : b < 0x80 := UInt8.lt_iff_toNat_lt.mpr $ Nat.lt_of_le_of_lt Nat.right_le_or $ UInt8.toNat_or n b ▸ h
    ⟨hn, List.forall_mem_cons.mpr ⟨hb, hl⟩⟩

/-- The model passes ASCII bytes. -/
theorem go_of_ascii {a : ByteArray} {i k : Nat} {hk : k ≤ a.size} (h : i ≤ k) (hb : ∀ b ∈ a.block i k, b < 0x80) :
    firstError?.go a i (Nat.le_trans h hk) = firstError?.go a k hk :=
  if e : i = k then go_congr e
  else
    have hlt : i < k := Nat.lt_of_le_of_ne h e
    have hi := Nat.lt_of_lt_of_le hlt hk
    have ⟨hc, hb⟩ := List.forall_mem_cons.mp (ByteArray.block_of_lt hlt hi ▸ hb)
    calc firstError?.go a i _
     _ = firstError?.go a (i + (Char.ofUInt8 a[i]).utf8Size) _ := go_of_some hi (utf8DecodeChar?_of_lt hi hc)
     _ = firstError?.go a (i + 1) (Nat.le_trans hlt hk) := go_congr (congrArg (i + ·) (utf8Size_ofUInt8 hc))
     _ = firstError?.go a k hk := go_of_ascii hlt hb
termination_by k - i

/-- **Refinement of `firstError?`.** The same scan with `USize` indices, skipping ASCII bytes
without decoding them, whole blocks at a time; `firstError?_eq_firstErrorFast` lets the compiler use
it instead. -/
@[inline]
public
def firstErrorFast (a : ByteArray) : Option Nat :=
  if hs : a.size < USize.size then loop a hs 0 (by simp) 0 else firstError?.go a 0 (Nat.zero_le _)
where
  /-- From `i` on; up to `k`, a block that is not all ASCII, character by character. -/
  loop (a : ByteArray) (hs : a.size < USize.size) (i : USize) (hi : i.toNat ≤ a.size) (k : USize) : Option Nat :=
    if h : i < a.usize then
      if hk : k ≤ i then
        let ⟨k, hk⟩ := ByteArray.blockEnd i a.usize h
        if a.foldBlock (· ||| ·) hk.right.left i 0 < 0x80 then
          loop a hs k (ByteArray.toNat_usize_of_lt hs ▸ USize.le_iff_toNat_le.mp hk.right.left) k
        else loop a hs i hi k
      else
        have hlt : i.toNat < a.size := (ByteArray.lt_usize_iff hs).mp h
        if a.uget i hlt < 0x80 then loop a hs (i + 1) (toNat_succ_of_lt hs hlt ▸ hlt) k
        else (decode? a hs i).casesEq (fun _ => some i.toNat) fun c hd =>
          have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some (decode?_eq hs i ▸ hd)
          loop a hs (i + c.utf8Size.toUSize) (toNat_add_of_le hs hle ▸ hle) k
    else none
  termination_by (a.size - i.toNat, (decide (k ≤ i)).toNat)
  decreasing_by
    · have := USize.lt_iff_toNat_lt.mp hk.left
      have := (ByteArray.lt_usize_iff hs).mp h
      exact .left _ _ (by omega)
    · have : ¬k ≤ i := USize.not_le.mpr hk.left
      simp_wf
      exact .right _ (by simp [*])
    · exact .left _ _ $ Nat.sub_lt_of_eq_add hlt Nat.one_pos (toNat_succ_of_lt hs hlt)
    · exact .left _ _ $ Nat.sub_lt_of_eq_add hlt c.utf8Size_pos
        (toNat_add_of_le hs hle)

/-- The refinement scans as the model does. -/
theorem loop_eq {a : ByteArray} {hs : a.size < USize.size} (i : USize) (hi : i.toNat ≤ a.size) (k : USize) :
    firstError?.go a i.toNat hi = firstErrorFast.loop a hs i hi k := by
  rw [firstErrorFast.loop]
  split
  next h =>
    have hlt := (ByteArray.lt_usize_iff hs).mp h
    split
    next =>
      match ByteArray.blockEnd i a.usize h with
      | ⟨k, hk⟩ =>
      show _ = ite ..
      split
      next hb =>
        have hb := (lt_of_foldl_or_lt $ ByteArray.foldBlock_eq hk.right.left i 0 ▸ hb).right
        exact (go_of_ascii (USize.le_iff_toNat_le.mp $ USize.le_of_lt hk.left) hb).trans (loop_eq k _ k)
      next => exact loop_eq i hi k
    next =>
      show _ = ite ..
      split
      next hb =>
        calc firstError?.go a i.toNat _
         _ = firstError?.go a (i.toNat + (Char.ofUInt8 _).utf8Size) _ := go_of_some hlt (utf8DecodeChar?_of_lt hlt hb)
         _ = firstError?.go a (i + 1).toNat _ :=
          go_congr $ (congrArg (i.toNat + ·) (utf8Size_ofUInt8 hb)).trans (toNat_succ_of_lt hs hlt).symm
         _ = firstErrorFast.loop a hs (i + 1) _ k := loop_eq (i + 1) _ k
      next =>
        exact (decode? a hs i).casesEq
          (fun hd => (go_of_none hlt $ decode?_eq hs i ▸ hd).trans $ Eq.symm $ Option.casesEq_none hd)
          (fun c hd =>
            have hd' := decode?_eq hs i ▸ hd
            have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd'
            calc firstError?.go a i.toNat _
             _ = firstError?.go a (i.toNat + c.utf8Size) _ := go_of_some hlt hd'
             _ = firstError?.go a (i + c.utf8Size.toUSize).toNat _ := go_congr (toNat_add_of_le hs hle).symm
             _ = firstErrorFast.loop a hs (i + c.utf8Size.toUSize) _ k := loop_eq _ (toNat_add_of_le hs hle ▸ hle) k
             _ = _ := Eq.symm (Option.casesEq_some hd))
  next h => exact go_of_ge $ h ∘ (ByteArray.lt_usize_iff hs).mpr
termination_by (a.size - i.toNat, (decide (k ≤ i)).toNat)
decreasing_by
  · have := USize.lt_iff_toNat_lt.mp hk.left
    exact .left _ _ (by omega)
  · have : ¬k ≤ i := USize.not_le.mpr hk.left
    simp_wf
    exact .right _ (by simp [*])
  · exact .left _ _ $ Nat.sub_lt_of_eq_add hlt Nat.one_pos (toNat_succ_of_lt hs hlt)
  · exact .left _ _ $ Nat.sub_lt_of_eq_add hlt c.utf8Size_pos (toNat_add_of_le hs hle)

@[csimp]
public
theorem firstError?_eq_firstErrorFast : @firstError? = @firstErrorFast := funext fun a =>
  firstErrorFast.fun_cases_unfolding a (firstError? a = ·) (fun _ => loop_eq 0 _ 0) (fun _ => rfl)

/-! ## Validated sources -/

/-- The bytes of a source file: valid UTF-8, and small enough to index with `USize`. -/
public
structure Source extends ByteArray.Small where
  valid : bytes.IsValidUTF8

/-- What an error says about the bytes. -/
public
def Error.Spec (a : ByteArray) : Error → Prop
  | .malformed i => i < a.size ∧ (a.extract 0 i).IsValidUTF8 ∧ a.utf8DecodeChar? i = none
  | .tooLarge => USize.size ≤ a.size

set_option experimental.intrinsic true in
set_option experimental.vcgen true in
/-- **Stop immediately.** Succeeds exactly on valid UTF-8; otherwise fails at the first byte where
no character can be decoded. `vcgen` proves the contract, error cases included, as `validate.spec`
(the "exceptions in contracts" of Lean 4.36). -/
public
def validate (a : ByteArray) : Except Error Unit
  ensures _ => a.IsValidUTF8 ∧ a.size < USize.size
  throws (e : Error) => e.Spec a := do
  if a.size < USize.size then
    match _h : firstError? a with
    | none => return ()
    | some i => throw (.malformed i)
  else throw .tooLarge
where finally
  | spec =>
    · exact firstError?_eq_none_iff.mp ‹_›
    · exact firstError?_eq_some ‹_›
    · exact Nat.le_of_not_lt ‹_›

open Std.WP in
/-- `validate.spec` as a plain statement about the result. -/
public
theorem validate_spec {bytes : ByteArray} {r} : validate bytes = r →
    match r with
    | .ok _ => bytes.IsValidUTF8 ∧ bytes.size < USize.size
    | .error e => e.Spec bytes := fun h =>
  Except.of_eq_wp h
    (fun
      | .ok (_ : Unit) => bytes.IsValidUTF8 ∧ bytes.size < USize.size
      | .error (e : Error) => e.Spec bytes)
    (Triple.iff.mp (validate.spec bytes) (Lean.Order.top_prop_eq.mpr trivial))

/-- The bytes as a validated source, or why not. -/
@[inline]
public
def Source.check (bytes : ByteArray) : Except Error Source :=
  match h : validate bytes with
  | .ok () =>
    have ⟨valid, small⟩ : _ ∧ _ := validate_spec h
    .ok { bytes, small, valid }
  | .error e => .error e

/-! ## Reading a validated source -/

/-- A position in a validated source, at the start of a character. At runtime it is an unboxed
`USize`. -/
public
structure Cursor (s : Source) where
  pos : USize
  pos_le : pos.toNat ≤ s.bytes.size
  rest : (s.bytes.extract pos.toNat s.bytes.size).IsValidUTF8

namespace Cursor

variable {s : Source}

public
theorem ext : ∀ {c d : Cursor s}, c.pos = d.pos → c = d
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- The cursor at the first character. -/
@[expose, inline]
public
def start (s : Source) : Cursor s :=
  ⟨0, Nat.zero_le _, ByteArray.extract_zero_size.symm ▸ s.valid⟩

/-- A character starts at a cursor before the end. -/
public
theorem isSome_decode (c : Cursor s) (h : c.pos.toNat < s.bytes.size) :
    (s.bytes.utf8DecodeChar? c.pos.toNat).isSome :=
  let ⟨_, hd, _⟩ := decode_of_valid c.rest h
  hd ▸ rfl

/-- The character at the cursor, kept a call: few characters are not ASCII, and core's decoder is
long to copy into every loop. -/
@[noinline]
public
def char (c : Cursor s) (h : c.pos.toNat < s.bytes.size) : Char :=
  (decode? s.bytes s.small c.pos).get (decode?_eq .. ▸ c.isSome_decode h)

theorem char_eq (c : Cursor s) (h : c.pos.toNat < s.bytes.size) :
    c.char h = s.bytes.utf8DecodeChar c.pos.toNat (c.isSome_decode h) := by
  simp [char, ByteArray.utf8DecodeChar, decode?_eq]

/-- The character at the cursor, and the cursor after it. -/
@[inline]
public
def step (c : Cursor s) (h : c.pos.toNat < s.bytes.size) : Char × Cursor s :=
  let ch := c.char h
  have hd : s.bytes.utf8DecodeChar? c.pos.toNat = some ch := by simp [ch, char_eq, ByteArray.utf8DecodeChar]
  have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  (ch, {
    pos := c.pos + ch.utf8Size.toUSize
    pos_le := toNat_add_of_le s.small hle ▸ hle
    rest := let ⟨_, hd', hv⟩ := decode_of_valid c.rest h
      toNat_add_of_le s.small hle ▸ Option.some.inj (hd'.symm.trans hd) ▸ hv
  })

public
theorem lt_of_lt_usize (c : Cursor s) (h : c.pos < s.usize) : c.pos.toNat < s.bytes.size :=
  s.lt_iff.mp h

/-- The model: decode with core's decoder. -/
@[inline]
public
def next? (c : Cursor s) : Option (Char × Cursor s) :=
  if h : c.pos < s.usize then some (c.step (c.lt_of_lt_usize h)) else none

/-- The cursor past an ASCII byte. -/
@[inline]
public
def ascii (c : Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : s.bytes[c.pos.toNat] < 0x80) :
    Cursor s :=
  {
    pos := c.pos + 1
    pos_le := toNat_succ_of_lt s.small h ▸ h
    rest := let ⟨_, hd, hv⟩ := decode_of_valid c.rest h
      have : _ = Char.ofUInt8 _ := Option.some.inj (hd.symm.trans (utf8DecodeChar?_of_lt h hb))
      toNat_succ_of_lt s.small h ▸ utf8Size_ofUInt8 hb ▸ this ▸ hv
  }

/-- At an ASCII byte, `step` is `ascii`. -/
theorem step_of_lt (c : Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : s.bytes[c.pos.toNat] < 0x80) :
    c.step h = (Char.ofUInt8 s.bytes[c.pos.toNat], c.ascii h hb) :=
  have e : c.char h = Char.ofUInt8 s.bytes[c.pos.toNat] := by
    simp [char_eq, ByteArray.utf8DecodeChar, utf8DecodeChar?_of_lt h hb]
  Prod.ext e (ext (by simp [step, ascii, e, utf8Size_ofUInt8 hb]))

/-- **Refinement of `next?`.** ASCII is decoded inline. -/
@[inline]
public
def nextFast? (c : Cursor s) : Option (Char × Cursor s) :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    if hb : s.bytes.uget c.pos hlt < 0x80 then
      some (Char.ofUInt8 (s.bytes.uget c.pos hlt), c.ascii hlt hb)
    else some (c.step hlt)
  else none

/-- At the end of the bytes there is no character. -/
public
theorem next?_end (c : Cursor s) (h : ¬c.pos < s.usize) : c.next? = none := dite_eq_right h

public
theorem pos_ascii (c : Cursor s) (h : c.pos.toNat < s.bytes.size) (hb) :
    (c.ascii h hb).pos.toNat = c.pos.toNat + 1 := toNat_succ_of_lt s.small h

public
theorem next?_ascii (c : Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : s.bytes[c.pos.toNat] < 0x80) :
    c.next? = some (Char.ofUInt8 s.bytes[c.pos.toNat], c.ascii h hb) :=
  (dite_eq_left (s.lt_iff.mpr h)).trans (congrArg some (step_of_lt c h hb))

@[csimp]
public
theorem next?_eq_nextFast? : @next? = @nextFast? := funext fun _ => funext fun c =>
  nextFast?.fun_cases_unfolding c (c.next? = ·)
    (fun _ hlt hb => c.next?_ascii hlt hb)
    (fun h _ _ => dite_eq_left h)
    (fun h => dite_eq_right h)

/-- What `next?` reads is the character decoded at the cursor, and it moves past its bytes. -/
public
theorem next?_eq_some {c d : Cursor s} {ch : Char} (h : c.next? = some (ch, d)) :
    s.bytes.utf8DecodeChar? c.pos.toNat = some ch ∧ d.pos.toNat = c.pos.toNat + ch.utf8Size :=
  if hlt : c.pos < s.usize then
    have e := Option.some.inj ((dite_eq_left hlt).symm.trans h)
    have hd : s.bytes.utf8DecodeChar? c.pos.toNat = some (c.step (c.lt_of_lt_usize hlt)).fst := by
      simp [step, char_eq, ByteArray.utf8DecodeChar]
    have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
    match ch, d, e with | _, _, rfl => ⟨hd, toNat_add_of_le s.small hle⟩
  else nomatch (dite_eq_right hlt).symm.trans h

/-- `next?` stops only at the end. -/
public
theorem next?_eq_none {c : Cursor s} (h : c.next? = none) : s.bytes.size ≤ c.pos.toNat :=
  if hlt : c.pos < s.usize then nomatch (dite_eq_left hlt).symm.trans h
  else Nat.le_of_not_lt (mt s.lt_iff.mpr hlt)

/-- `next?` moves on: the distance to the end shrinks. -/
public
theorem sub_lt_of_next? {c d : Cursor s} {ch : Char} (h : c.next? = some (ch, d)) :
    s.bytes.size - d.pos.toNat < s.bytes.size - c.pos.toNat :=
  match next?_eq_some h with
  | ⟨hd, e⟩ => Nat.sub_lt_of_eq_add
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ch.utf8Size_pos)
        (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd))
      ch.utf8Size_pos e

/-- The characters from the cursor on. -/
@[expose]
public
def toList (c : Cursor s) : List Char :=
  c.next?.pelim [] fun p _h => p.fst :: toList p.snd
termination_by s.bytes.size - c.pos.toNat
decreasing_by exact sub_lt_of_next? _h

public
instance : FiniteStream (Cursor s) Char where
  next?
  toList
  toList_eq c := (toList.eq_1 c).trans (match c.next? with | none | some _ => rfl)

end Cursor
end Utf8
