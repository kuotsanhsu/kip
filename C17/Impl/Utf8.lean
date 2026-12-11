module

public import C17.Impl.FiniteStream
public import C17.Impl.Small
public import Std.WP

@[expose] public section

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
2. `firstErrorFast` scans with `USize` indices and skips ASCII bytes without decoding them.
3. `Cursor` reads a validated `Source` as a stream of characters; its `next?` cannot fail, and
   `nextFast?` decodes ASCII inline.

The cursor's characters, encoded again, are exactly the bytes it has left
(`Cursor.utf8Encode_toList`), so every theorem about lexing the stream is a theorem about the
file's characters. -/

open ByteArray (IsValidUTF8)

namespace Utf8

/-- Why the bytes are not a source file. -/
inductive Error where
  /-- No character can be decoded at byte `offset`, although all bytes before it decode. -/
  | malformed (offset : Nat)
  /-- The file is too large to index with `USize` (impossible for a file in memory). -/
  | tooLarge
  deriving Repr, DecidableEq, Inhabited

/-! ## Decoding one character -/

open ByteArray.utf8DecodeChar? in
/-- An ASCII byte is a whole character. -/
theorem parseFirstByte_of_lt {b : UInt8} (hb : b < 0x80) : parseFirstByte b = .done := by
  have h : b &&& 0x80 = 0 := Eq.subst (motive := (· &&& 0x80 = 0)) UInt8.ofNat_toNat
    ((by decide : ∀ n : Fin 128, (UInt8.ofNat n.val &&& 0x80) = 0)
      ⟨b.toNat, UInt8.lt_iff_toNat_lt.mp hb⟩)
  simp [parseFirstByte, h]

/-- An ASCII byte decodes to itself. -/
theorem utf8DecodeChar?_of_lt {a : ByteArray} {i : Nat} (h : i < a.size) (hb : a[i] < 0x80) :
    a.utf8DecodeChar? i = some (Char.ofUInt8 a[i]) := by
  unfold ByteArray.utf8DecodeChar?; simp only [h, ↓reduceDIte]
  split <;> (rename_i hp; rw [parseFirstByte_of_lt hb] at hp; try cases hp)
  rfl

/-- An ASCII character takes one byte. -/
theorem utf8Size_ofUInt8 {b : UInt8} (hb : b < 0x80) : (Char.ofUInt8 b).utf8Size = 1 :=
  Char.utf8Size_eq_one_iff.mpr <| UInt32.le_iff_toNat_le.mpr <| by
    have := UInt8.lt_iff_toNat_lt.mp hb; simp only [Char.ofUInt8, UInt8.toNat_toUInt32,
      UInt8.reduceToNat, UInt32.reduceToNat] at *; omega

/-- A decoded character's bytes are its encoding. -/
theorem extract_of_decode {a : ByteArray} {i : Nat} {c : Char}
    (hd : a.utf8DecodeChar? i = some c) : a.extract i (i + c.utf8Size) = [c].utf8Encode := by
  have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  have hs := String.toByteArray_utf8EncodeChar_of_utf8DecodeChar?_eq_some
    (ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract.symm.trans hd)
  rw [ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left (by omega)] at hs
  exact hs.symm.trans List.utf8Encode_singleton.symm

/-- After a decoded character, the bytes before it still decode. -/
theorem valid_extract_step {a : ByteArray} {i : Nat} {c : Char} (hv : (a.extract 0 i).IsValidUTF8)
    (hd : a.utf8DecodeChar? i = some c) : (a.extract 0 (i + c.utf8Size)).IsValidUTF8 :=
  Eq.subst (motive := ByteArray.IsValidUTF8)
    (ByteArray.extract_eq_extract_append_extract i (Nat.zero_le _) (Nat.le_add_right ..)).symm
    (Eq.subst (motive := fun b => (a.extract 0 i ++ b).IsValidUTF8) (extract_of_decode hd).symm
      (hv.append ByteArray.isValidUTF8_utf8Encode))

/-- A valid nonempty rest starts with a character, and what follows it is valid. -/
theorem decode_of_valid {a : ByteArray} {i : Nat} (hv : (a.extract i a.size).IsValidUTF8)
    (hi : i < a.size) : ∃ c, a.utf8DecodeChar? i = some c ∧
      (a.extract (i + c.utf8Size) a.size).IsValidUTF8 :=
  match hv with
  | ⟨[], hm⟩ => absurd (congrArg ByteArray.size hm) (by simp [List.utf8Encode_nil]; omega)
  | ⟨c :: l, hm⟩ =>
    have hd0 : (a.extract i a.size).utf8DecodeChar? 0 = some c :=
      (congrArg (·.utf8DecodeChar? 0) hm).trans (List.utf8DecodeChar?_utf8Encode_cons ..)
    have he := ByteArray.eq_of_utf8DecodeChar?_eq_some hd0
    ⟨c, ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract.trans hd0, by
      rw [ByteArray.extract_extract, ByteArray.size_extract,
        show min (i + (min a.size a.size - i)) a.size = a.size by omega,
        ← List.utf8Encode_singleton] at he
      exact ByteArray.isValidUTF8_utf8Encode_singleton_append_iff.mp
        (Eq.subst (motive := ByteArray.IsValidUTF8) he ⟨c :: l, hm⟩)⟩

/-! ## Finding the first error: the model -/

/-- The offset of the first byte at which decoding fails, if any. -/
def firstError? (a : ByteArray) : Option Nat := go a 0 (Nat.zero_le _)
where
  go (a : ByteArray) (i : Nat) (_hi : i ≤ a.size) : Option Nat :=
    if i < a.size then
      match hd : a.utf8DecodeChar? i with
      | none => some i
      | some c => go a (i + c.utf8Size) (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)
    else none
  termination_by a.size - i
  decreasing_by have := c.utf8Size_pos; omega

/-- The model finds no error exactly on valid UTF-8 from `i` on. -/
theorem go_eq_none_iff {a : ByteArray} {i : Nat} {hi : i ≤ a.size} :
    firstError?.go a i hi = none ↔ (a.extract i a.size).IsValidUTF8 := by
  fun_induction firstError?.go with
  | case1 i hi h hd =>
    exact ⟨nofun, fun hv => match decode_of_valid hv h with
      | ⟨_, hc, _⟩ => nomatch hd.symm.trans hc⟩
  | case2 i hi h c hd ih =>
    exact ih.trans ⟨fun hv =>
      Eq.subst (motive := ByteArray.IsValidUTF8)
        (ByteArray.extract_eq_extract_append_extract (i + c.utf8Size) (Nat.le_add_right ..)
          (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)).symm
        ((Eq.subst (motive := ByteArray.IsValidUTF8) (extract_of_decode hd).symm
          ByteArray.isValidUTF8_utf8Encode).append hv),
      fun hv => match decode_of_valid hv h with
        | ⟨_, hd', hv'⟩ =>
          Eq.subst (motive := fun d : Char => (a.extract (i + d.utf8Size) a.size).IsValidUTF8)
            (Option.some.inj (hd'.symm.trans hd)) hv'⟩
  | case3 i hi h =>
    exact ⟨fun _ => Eq.subst (motive := ByteArray.IsValidUTF8)
      (show a.extract i a.size = ByteArray.empty by simp; omega).symm ByteArray.isValidUTF8_empty,
      fun _ => rfl⟩

/-- Where the model finds an error, the bytes before it decode and no character starts there. -/
theorem go_eq_some {a : ByteArray} {i : Nat} {hi : i ≤ a.size} {j : Nat}
    (hv : (a.extract 0 i).IsValidUTF8) (h : firstError?.go a i hi = some j) :
    j < a.size ∧ (a.extract 0 j).IsValidUTF8 ∧ a.utf8DecodeChar? j = none := by
  fun_induction firstError?.go with
  | case1 i hi hlt hd =>
    exact Eq.subst
      (motive := fun k => k < a.size ∧ (a.extract 0 k).IsValidUTF8 ∧ a.utf8DecodeChar? k = none)
      (Option.some.inj h) ⟨hlt, hv, hd⟩
  | case2 i hi hlt c hd ih => exact ih (valid_extract_step hv hd) h
  | case3 => cases h

/-- **The model's contract.** No error: the bytes are valid UTF-8. -/
theorem firstError?_eq_none_iff {a : ByteArray} : firstError? a = none ↔ a.IsValidUTF8 :=
  go_eq_none_iff.trans (iff_of_eq (congrArg ByteArray.IsValidUTF8 ByteArray.extract_zero_size))

/-- **The model's contract.** An error at `j`: the bytes before `j` are valid UTF-8, and no
character starts at `j`. -/
theorem firstError?_eq_some {a : ByteArray} {j : Nat} (h : firstError? a = some j) :
    j < a.size ∧ (a.extract 0 j).IsValidUTF8 ∧ a.utf8DecodeChar? j = none :=
  go_eq_some (by simp [ByteArray.isValidUTF8_empty]) h

/-! ## Finding the first error: the refinement -/

/-- Within an array small enough, adding to an index does not wrap. -/
theorem toNat_add_of_le {a : ByteArray} (hs : a.size < USize.size) {i : USize} {n : Nat}
    (h : i.toNat + n ≤ a.size) : (i + n.toUSize).toNat = i.toNat + n :=
  USize.toNat_add_of_lt (Nat.lt_of_le_of_lt h hs)

theorem toNat_succ_of_lt {a : ByteArray} (hs : a.size < USize.size) {i : USize}
    (h : i.toNat < a.size) : (i + 1).toNat = i.toNat + 1 :=
  USize.toNat_succ_of_lt (Nat.lt_of_le_of_lt h hs)

/-- **Refinement of `firstError?`.** The same scan with `USize` indices, skipping ASCII bytes
without decoding them; `firstError?_eq_firstErrorFast` lets the compiler use it instead. -/
@[inline] def firstErrorFast (a : ByteArray) : Option Nat :=
  if hs : a.size < USize.size then loop a hs 0 (by simp) else firstError?.go a 0 (Nat.zero_le _)
where
  loop (a : ByteArray) (hs : a.size < USize.size) (i : USize) (hi : i.toNat ≤ a.size) :
      Option Nat :=
    if h : i < a.usize then
      have hlt : i.toNat < a.size := (ByteArray.lt_usize_iff hs).mp h
      if a.uget i hlt < 0x80 then loop a hs (i + 1) (by rw [toNat_succ_of_lt hs hlt]; omega)
      else match hd : a.utf8DecodeChar? i.toNat with
        | none => some i.toNat
        | some c => loop a hs (i + c.utf8Size.toUSize)
            (Eq.subst (motive := (· ≤ a.size))
              (toNat_add_of_le hs (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)).symm
              (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd))
    else none
  termination_by a.size - i.toNat
  decreasing_by
    · rw [toNat_succ_of_lt hs hlt]; omega
    · have := c.utf8Size_pos; rw [toNat_add_of_le hs
        (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)]; omega

/-- The refinement scans as the model does. -/
theorem loop_eq {a : ByteArray} {hs : a.size < USize.size} {i : USize} {hi : i.toNat ≤ a.size} :
    firstErrorFast.loop a hs i hi = firstError?.go a i.toNat hi := by
  fun_induction firstErrorFast.loop with
  | case1 i hi h hlt hb ih =>
    rw [ih]; (conv => rhs; unfold firstError?.go); simp only [hlt, ↓reduceIte]; split
    · next hd => exact absurd (utf8DecodeChar?_of_lt hlt hb) (by rw [hd]; nofun)
    · next c hd =>
      cases Option.some.inj ((utf8DecodeChar?_of_lt hlt hb).symm.trans hd)
      have hb' : a[i.toNat] < 0x80 := hb; simp only [toNat_succ_of_lt hs hlt, utf8Size_ofUInt8 hb']
  | case2 i hi h hlt hb hd =>
    (conv => rhs; unfold firstError?.go); simp only [hlt, ↓reduceIte]; split <;> simp_all
  | case3 i hi h hlt hb c hd ih =>
    rw [ih]; (conv => rhs; unfold firstError?.go); simp only [hlt, ↓reduceIte]; split
    · simp_all
    · next d hd' =>
      cases Option.some.inj (hd.symm.trans hd'); congr 1; exact toNat_add_of_le hs
        (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)
  | case4 i hi h =>
    unfold firstError?.go
    exact (ite_eq_right fun hlt => h ((ByteArray.lt_usize_iff hs).mpr hlt)).symm

@[csimp]
theorem firstError?_eq_firstErrorFast : @firstError? = @firstErrorFast := funext fun a => by
  unfold firstError? firstErrorFast; split
  · exact (loop_eq (i := 0)).symm
  · rfl

/-! ## Validated sources -/

/-- The bytes of a source file: valid UTF-8, and small enough to index with `USize`. -/
structure Source extends ByteArray.Small where
  valid : bytes.IsValidUTF8

/-- What an error says about the bytes. -/
def Error.Spec (a : ByteArray) : Error → Prop
  | .malformed i => i < a.size ∧ (a.extract 0 i).IsValidUTF8 ∧ a.utf8DecodeChar? i = none
  | .tooLarge => USize.size ≤ a.size

set_option experimental.intrinsic true in
set_option experimental.vcgen true in
/-- **Stop immediately.** Succeeds exactly on valid UTF-8; otherwise fails at the first byte where
no character can be decoded. `vcgen` proves the contract, error cases included, as `validate.spec`
(the "exceptions in contracts" of Lean 4.36). -/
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
theorem validate_spec (bytes : ByteArray) :
    match validate bytes with
    | .ok _ => bytes.IsValidUTF8 ∧ bytes.size < USize.size
    | .error e => e.Spec bytes :=
  Except.of_eq_wp rfl
    (fun
      | .ok (_ : Unit) => bytes.IsValidUTF8 ∧ bytes.size < USize.size
      | .error (e : Error) => e.Spec bytes)
    (Triple.iff.mp (validate.spec bytes) (Lean.Order.top_prop_eq.mpr trivial))

/-- The bytes as a validated source, or why not. -/
@[inline]
def Source.check (bytes : ByteArray) : Except Error Source :=
  match h : validate bytes with
  | .ok () =>
    have hv := Eq.mp
      (congrArg
        (fun
          | .ok _ => bytes.IsValidUTF8 ∧ bytes.size < USize.size
          | .error e => e.Spec bytes) h)
      (validate_spec bytes)
    .ok { bytes, small := hv.2, valid := hv.1 }
  | .error e => .error e

/-! ## Reading a validated source -/

/-- A position in a validated source, at the start of a character. At runtime it is an unboxed
`USize`. -/
structure Cursor (s : Source) where
  pos : USize
  pos_le : pos.toNat ≤ s.bytes.size
  rest : (s.bytes.extract pos.toNat s.bytes.size).IsValidUTF8

namespace Cursor

variable {s : Source}

theorem ext : ∀ {c d : Cursor s}, c.pos = d.pos → c = d
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- The cursor at the first character. -/
@[inline]
def start (s : Source) : Cursor s :=
  ⟨0, Nat.zero_le _,
    Eq.subst (motive := ByteArray.IsValidUTF8) ByteArray.extract_zero_size.symm s.valid⟩

/-- A character starts at a cursor before the end. -/
theorem isSome_decode (c : Cursor s) (h : c.pos.toNat < s.bytes.size) :
    (s.bytes.utf8DecodeChar? c.pos.toNat).isSome :=
  match decode_of_valid c.rest h with
  | ⟨_, hd, _⟩ => Eq.subst (motive := (Option.isSome · = true)) hd.symm rfl

/-- The character at the cursor, and the cursor after it. -/
@[inline]
def step (c : Cursor s) (h : c.pos.toNat < s.bytes.size) : Char × Cursor s :=
  let ch := s.bytes.utf8DecodeChar c.pos.toNat (c.isSome_decode h)
  have hd : s.bytes.utf8DecodeChar? c.pos.toNat = some ch := by simp [ch, ByteArray.utf8DecodeChar]
  have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  (ch, ⟨c.pos + ch.utf8Size.toUSize,
    Eq.subst (motive := (· ≤ s.bytes.size)) (toNat_add_of_le s.small hle).symm hle,
    Eq.subst (motive := fun k => (s.bytes.extract k s.bytes.size).IsValidUTF8)
      (toNat_add_of_le s.small hle).symm
      (match decode_of_valid c.rest h with
        | ⟨_, hd', hv⟩ =>
          Eq.subst (motive := fun d : Char =>
              (s.bytes.extract (c.pos.toNat + d.utf8Size) s.bytes.size).IsValidUTF8)
            (Option.some.inj (hd'.symm.trans hd)) hv)⟩)

theorem lt_of_lt_usize (c : Cursor s) (h : c.pos < s.usize) : c.pos.toNat < s.bytes.size :=
  s.lt_iff.mp h

/-- The model: decode with core's decoder. -/
@[inline]
def next? (c : Cursor s) : Option (Char × Cursor s) :=
  if h : c.pos < s.usize then some (c.step (c.lt_of_lt_usize h)) else none

/-- The cursor past an ASCII byte. -/
@[inline]
def ascii (c : Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : s.bytes[c.pos.toNat] < 0x80) :
    Cursor s :=
  ⟨c.pos + 1, by rw [toNat_succ_of_lt s.small h]; omega,
    Eq.subst (motive := fun k => (s.bytes.extract k s.bytes.size).IsValidUTF8)
      (toNat_succ_of_lt s.small h).symm
      (match decode_of_valid c.rest h with
        | ⟨_, hd, hv⟩ =>
          Eq.subst
            (motive := fun k => (s.bytes.extract (c.pos.toNat + k) s.bytes.size).IsValidUTF8)
            (utf8Size_ofUInt8 hb)
            (Eq.subst (motive := fun d : Char =>
                (s.bytes.extract (c.pos.toNat + d.utf8Size) s.bytes.size).IsValidUTF8)
              (Option.some.inj (hd.symm.trans (utf8DecodeChar?_of_lt h hb))) hv))⟩

/-- At an ASCII byte, `step` is `ascii`. -/
theorem step_of_lt (c : Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : s.bytes[c.pos.toNat] < 0x80) :
    c.step h = (Char.ofUInt8 s.bytes[c.pos.toNat], c.ascii h hb) :=
  have e : s.bytes.utf8DecodeChar c.pos.toNat (c.isSome_decode h) =
      Char.ofUInt8 s.bytes[c.pos.toNat] := by
    simp [ByteArray.utf8DecodeChar, utf8DecodeChar?_of_lt h hb]
  Prod.ext e (ext (by simp only [step, ascii, e, utf8Size_ofUInt8 hb]; rfl))

/-- **Refinement of `next?`.** ASCII is decoded inline. -/
@[inline]
def nextFast? (c : Cursor s) : Option (Char × Cursor s) :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    if hb : s.bytes.uget c.pos hlt < 0x80 then
      some (Char.ofUInt8 (s.bytes.uget c.pos hlt), c.ascii hlt hb)
    else some (c.step hlt)
  else none

theorem next?_ascii (c : Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : s.bytes[c.pos.toNat] < 0x80) :
    c.next? = some (Char.ofUInt8 s.bytes[c.pos.toNat], c.ascii h hb) :=
  (dite_eq_left (s.lt_iff.mpr h)).trans (congrArg some (step_of_lt c h hb))

@[csimp]
theorem next?_eq_nextFast? : @next? = @nextFast? := funext fun _ => funext fun c => by
  unfold nextFast?; split
  · next h =>
    dsimp only; split
    · exact c.next?_ascii _ ‹_›
    · exact dite_eq_left h
  · next h => exact dite_eq_right h

/-- What `next?` reads is the character decoded at the cursor, and it moves past its bytes. -/
theorem next?_eq_some {c d : Cursor s} {ch : Char} (h : c.next? = some (ch, d)) :
    s.bytes.utf8DecodeChar? c.pos.toNat = some ch ∧ d.pos.toNat = c.pos.toNat + ch.utf8Size := by
  unfold next? at h; split at h
  · next hlt =>
    cases h
    have hd : s.bytes.utf8DecodeChar? c.pos.toNat = some (c.step (c.lt_of_lt_usize hlt)).1 := by
      simp [step, ByteArray.utf8DecodeChar]
    exact ⟨hd, toNat_add_of_le s.small (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)⟩
  · cases h

/-- `next?` stops only at the end. -/
theorem next?_eq_none {c : Cursor s} (h : c.next? = none) : s.bytes.size ≤ c.pos.toNat := by
  unfold next? at h; split at h
  · cases h
  · next hlt => exact Nat.le_of_not_lt (mt s.lt_iff.mpr hlt)

/-- The characters from the cursor on. -/
def toList (c : Cursor s) : List Char :=
  match _h : c.next? with
  | none => []
  | some (ch, d) => ch :: toList d
termination_by s.bytes.size - c.pos.toNat
decreasing_by
  have ⟨hd, e⟩ := next?_eq_some _h; have := ch.utf8Size_pos;
    have := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd; omega

instance : FiniteStream (Cursor s) Char where
  next?
  toList
  toList_eq c := by rw [toList]; split <;> rename_i h <;> rw [h]

end Cursor
end Utf8
