module

public import C17.Impl.FiniteStream
public import C17.Impl.Small
public import Std.WP

@[expose] public section

/-! # UTF-8 source files

**ID 5.1.1.2p1, phase 1** `Behavior.sourceCharacters`: the bytes of a source file are read as UTF-8,
one Unicode scalar value per source character. **Policy: stop immediately.** Ill-formed UTF-8 stops
translation, before any character is produced, at the first byte where no character can be
decoded; nothing is replaced or skipped.

The specification is core Lean's: `ByteArray.IsValidUTF8 b` says `b = m.utf8Encode` for some list
`m` of characters, and `ByteArray.utf8DecodeChar? b i` decodes the character starting at byte `i`.
On top of it, in refinements that `@[csimp]` lets the compiler swap in:

1. `firstError?` finds the first failure with core's decoder and `Nat` indices; `Source.check` and
   `Source.validate` turn its result into an error or a validated `Source`.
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
theorem parseFirstByte_of_lt {b : UInt8} (hb : b < 0x80) : parseFirstByte b = .done := by
  have h : b &&& 0x80 = 0 := by
    have key : ∀ n : Fin 128, (UInt8.ofNat n.val &&& 0x80) = 0 := by decide
    have hb' : b.toNat < 128 := by simpa [UInt8.lt_iff_toNat_lt] using hb
    simpa [UInt8.ofNat_toNat] using key ⟨b.toNat, hb'⟩
  simp [parseFirstByte, h]

/-- An ASCII byte decodes to itself. -/
theorem utf8DecodeChar?_of_lt {a : ByteArray} {i : Nat} (h : i < a.size) (hb : a[i] < 0x80) :
    a.utf8DecodeChar? i = some (Char.ofUInt8 a[i]) := by
  unfold ByteArray.utf8DecodeChar?
  simp only [h, ↓reduceDIte]
  split
  all_goals (rename_i hp; rw [parseFirstByte_of_lt hb] at hp; try cases hp)
  rfl

theorem utf8Size_ofUInt8 {b : UInt8} (hb : b < 0x80) : (Char.ofUInt8 b).utf8Size = 1 := by
  rw [Char.utf8Size_eq_one_iff]
  rw [UInt8.lt_iff_toNat_lt] at hb
  simp only [Char.ofUInt8, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]
  simp at hb ⊢; omega

/-- A decoded character's bytes are its encoding. -/
theorem extract_of_decode {a : ByteArray} {i : Nat} {c : Char} (hd : a.utf8DecodeChar? i = some c) :
    a.extract i (i + c.utf8Size) = [c].utf8Encode := by
  have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract] at hd
  have := String.toByteArray_utf8EncodeChar_of_utf8DecodeChar?_eq_some hd
  rw [ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left (by omega)] at this
  rw [← this, List.utf8Encode_singleton]

/-- After a decoded character, the bytes before it still decode. -/
theorem valid_extract_step {a : ByteArray} {i : Nat} {c : Char} (hv : (a.extract 0 i).IsValidUTF8)
    (hd : a.utf8DecodeChar? i = some c) : (a.extract 0 (i + c.utf8Size)).IsValidUTF8 := by
  have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  rw [ByteArray.extract_eq_extract_append_extract i (Nat.zero_le _) (Nat.le_add_right ..)]
  rw [extract_of_decode hd]
  exact hv.append ByteArray.isValidUTF8_utf8Encode

/-- A valid nonempty rest starts with a character, and what follows it is valid. -/
theorem decode_of_valid {a : ByteArray} {i : Nat} (hv : (a.extract i a.size).IsValidUTF8)
    (hi : i < a.size) : ∃ c, a.utf8DecodeChar? i = some c ∧
      (a.extract (i + c.utf8Size) a.size).IsValidUTF8 := by
  obtain ⟨m, hm⟩ := hv
  match m, hm with
  | [], hm =>
    have := congrArg ByteArray.size hm
    simp [List.utf8Encode_nil] at this; omega
  | c :: l, hm =>
    refine ⟨c, ?_, ?_⟩
    · rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract, hm, List.utf8DecodeChar?_utf8Encode_cons]
    · have hd : (a.extract i a.size).utf8DecodeChar? 0 = some c := by
        rw [hm, List.utf8DecodeChar?_utf8Encode_cons]
      have e := ByteArray.eq_of_utf8DecodeChar?_eq_some hd
      rw [ByteArray.extract_extract, ByteArray.size_extract,
        show min (i + (min a.size a.size - i)) a.size = a.size by omega,
        ← List.utf8Encode_singleton] at e
      have hv : (a.extract i a.size).IsValidUTF8 := .intro _ hm
      rw [e] at hv
      exact ByteArray.isValidUTF8_utf8Encode_singleton_append_iff.mp hv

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
    simp only [reduceCtorEq, false_iff]
    intro hv
    obtain ⟨c, hc, _⟩ := decode_of_valid hv h
    rw [hd] at hc; cases hc
  | case2 i hi h c hd ih =>
    rw [ih]
    constructor
    · intro hv
      rw [ByteArray.extract_eq_extract_append_extract (i + c.utf8Size) (Nat.le_add_right ..)
        (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)]
      refine ByteArray.IsValidUTF8.append ?_ hv
      have := valid_extract_step (a := a.extract i a.size) (i := 0) (by simp [ByteArray.isValidUTF8_empty])
        (by rwa [← ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract])
      rwa [ByteArray.extract_extract, Nat.add_zero, Nat.zero_add,
        Nat.min_eq_left (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)] at this
    · intro hv
      obtain ⟨d, hd', hv'⟩ := decode_of_valid hv h
      rw [hd] at hd'; cases hd'; exact hv'
  | case3 i hi h =>
    simp only [true_iff]
    rw [show a.extract i a.size = ByteArray.empty by simp; omega]
    exact ByteArray.isValidUTF8_empty

/-- Where the model finds an error, the bytes before it decode and no character starts there. -/
theorem go_eq_some {a : ByteArray} {i : Nat} {hi : i ≤ a.size} {j : Nat}
    (hv : (a.extract 0 i).IsValidUTF8) (h : firstError?.go a i hi = some j) :
    j < a.size ∧ (a.extract 0 j).IsValidUTF8 ∧ a.utf8DecodeChar? j = none := by
  fun_induction firstError?.go with
  | case1 i hi hlt hd => cases h; exact ⟨hlt, hv, hd⟩
  | case2 i hi hlt c hd ih => exact ih (valid_extract_step hv hd) h
  | case3 => cases h

/-- **The model's contract.** No error: the bytes are valid UTF-8. -/
theorem firstError?_eq_none_iff {a : ByteArray} : firstError? a = none ↔ a.IsValidUTF8 := by
  rw [firstError?, go_eq_none_iff, ByteArray.extract_zero_size]

/-- **The model's contract.** An error at `j`: the bytes before `j` are valid UTF-8, and no
character starts at `j`. -/
theorem firstError?_eq_some {a : ByteArray} {j : Nat} (h : firstError? a = some j) :
    j < a.size ∧ (a.extract 0 j).IsValidUTF8 ∧ a.utf8DecodeChar? j = none :=
  go_eq_some (by simp [ByteArray.isValidUTF8_empty]) h

/-! ## Finding the first error: the refinement -/

theorem toNat_usize {a : ByteArray} (hs : a.size < USize.size) : a.usize.toNat = a.size :=
  USize.toNat_ofNat_of_lt' hs

theorem toNat_add_of_le {a : ByteArray} (hs : a.size < USize.size) {i : USize} {n : Nat}
    (h : i.toNat + n ≤ a.size) : (i + n.toUSize).toNat = i.toNat + n := by
  have e : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat_of_lt' (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem toNat_succ_of_lt {a : ByteArray} (hs : a.size < USize.size) {i : USize}
    (h : i.toNat < a.size) : (i + 1).toNat = i.toNat + 1 := by
  have e : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Refinement of `firstError?`.** The same scan with `USize` indices, skipping ASCII bytes
without decoding them; `firstError?_eq_firstErrorFast` lets the compiler use it instead. -/
@[inline] def firstErrorFast (a : ByteArray) : Option Nat :=
  if hs : a.size < USize.size then loop a hs 0 (by simp) else firstError?.go a 0 (Nat.zero_le _)
where
  loop (a : ByteArray) (hs : a.size < USize.size) (i : USize) (hi : i.toNat ≤ a.size) : Option Nat :=
    if h : i < a.usize then
      have hlt : i.toNat < a.size := toNat_usize hs ▸ USize.lt_iff_toNat_lt.mp h
      if a.uget i hlt < 0x80 then loop a hs (i + 1) (by rw [toNat_succ_of_lt hs hlt]; omega)
      else match hd : a.utf8DecodeChar? i.toNat with
        | none => some i.toNat
        | some c => loop a hs (i + c.utf8Size.toUSize)
            (by rw [toNat_add_of_le hs (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)]
                exact ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)
    else none
  termination_by a.size - i.toNat
  decreasing_by
    · rw [toNat_succ_of_lt hs hlt]; omega
    · have := c.utf8Size_pos
      rw [toNat_add_of_le hs (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)]; omega

theorem loop_eq {a : ByteArray} {hs : a.size < USize.size} {i : USize} {hi : i.toNat ≤ a.size} :
    firstErrorFast.loop a hs i hi = firstError?.go a i.toNat hi := by
  fun_induction firstErrorFast.loop with
  | case1 i hi h hlt hb ih =>
    rw [ih]
    conv => rhs; unfold firstError?.go
    have hb' : a[i.toNat] < 0x80 := hb
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hd; rw [utf8DecodeChar?_of_lt hlt hb'] at hd; cases hd
    · rename_i c hd
      rw [utf8DecodeChar?_of_lt hlt hb'] at hd; cases hd
      simp only [toNat_succ_of_lt hs hlt, utf8Size_ofUInt8 hb']
  | case2 i hi h hlt hb hd =>
    conv => rhs; unfold firstError?.go
    simp only [hlt, ↓reduceIte]
    split <;> simp_all
  | case3 i hi h hlt hb c hd ih =>
    rw [ih]
    conv => rhs; unfold firstError?.go
    simp only [hlt, ↓reduceIte]
    split
    · simp_all
    · rename_i d hd'
      rw [hd] at hd'; cases hd'
      congr 1
      rw [toNat_add_of_le hs (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)]
  | case4 i hi h =>
    unfold firstError?.go
    have : ¬ i.toNat < a.size := fun hlt => h (USize.lt_iff_toNat_lt.mpr (toNat_usize hs ▸ hlt))
    simp [this]

@[csimp] theorem firstError?_eq_firstErrorFast : @firstError? = @firstErrorFast := by
  funext a
  unfold firstError? firstErrorFast
  split
  · rw [loop_eq]; simp only [USize.toNat_zero]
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
  throws (e : Error) => e.Spec a
  := do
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
  Except.of_eq_wp rfl fun
    | .ok (_ : Unit) => bytes.IsValidUTF8 ∧ bytes.size < USize.size
    | .error (e : Error) => e.Spec bytes
    (Triple.iff.mp (validate.spec bytes) (Lean.Order.top_prop_eq.mpr trivial))

/-- The bytes as a validated source, or why not. -/
@[inline]
def Source.check (bytes : ByteArray) : Except Error Source :=
  match h : validate bytes with
  | .ok () =>
    have := validate_spec bytes
    .ok {bytes, small := by rw [h] at this; exact this.2, valid := by rw [h] at this; exact this.1}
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

theorem ext {c d : Cursor s} (h : c.pos = d.pos) : c = d := by
  cases c; cases d; cases h; rfl

@[inline]
def start (s : Source) : Cursor s :=
  ⟨0, by simp, by simpa [ByteArray.extract_zero_size] using s.valid⟩

theorem isSome_decode (c : Cursor s) (h : c.pos.toNat < s.bytes.size) :
    (s.bytes.utf8DecodeChar? c.pos.toNat).isSome :=
  match decode_of_valid c.rest h with | ⟨_, hd, _⟩ => by simp [hd]

/-- The character at the cursor, and the cursor after it. -/
@[inline]
def step (c : Cursor s) (h : c.pos.toNat < s.bytes.size) : Char × Cursor s :=
  let ch := s.bytes.utf8DecodeChar c.pos.toNat (c.isSome_decode h)
  have hd : s.bytes.utf8DecodeChar? c.pos.toNat = some ch := by simp [ch, ByteArray.utf8DecodeChar]
  have hle := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  (ch, ⟨c.pos + ch.utf8Size.toUSize, by rw [toNat_add_of_le s.small hle]; exact hle, by
    rw [toNat_add_of_le s.small hle]
    obtain ⟨d, hd', hv⟩ := decode_of_valid c.rest h
    rw [hd] at hd'; cases hd'; exact hv⟩)

theorem lt_of_lt_usize (c : Cursor s) (h : c.pos < s.usize) : c.pos.toNat < s.bytes.size :=
  trans (USize.lt_iff_toNat_lt.mp h) s.toNat_usize

/-- The model: decode with core's decoder. -/
@[inline]
def next? (c : Cursor s) : Option (Char × Cursor s) :=
  if h : c.pos < s.usize then some (c.step (c.lt_of_lt_usize h)) else none

/-- The cursor past an ASCII byte. -/
@[inline]
def ascii (c : Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : s.bytes[c.pos.toNat] < 0x80) :
    Cursor s :=
  ⟨c.pos + 1, by rw [toNat_succ_of_lt s.small h]; omega, by
    rw [toNat_succ_of_lt s.small h]
    obtain ⟨d, hd, hv⟩ := decode_of_valid c.rest h
    rw [utf8DecodeChar?_of_lt h hb] at hd; cases hd
    rwa [utf8Size_ofUInt8 hb] at hv⟩

theorem step_of_lt (c : Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : s.bytes[c.pos.toNat] < 0x80) :
    c.step h = (Char.ofUInt8 s.bytes[c.pos.toNat], c.ascii h hb) := by
  have hd := utf8DecodeChar?_of_lt h hb
  have e : s.bytes.utf8DecodeChar c.pos.toNat (c.isSome_decode h) = Char.ofUInt8 s.bytes[c.pos.toNat] := by
    simp [ByteArray.utf8DecodeChar, hd]
  refine Prod.ext e (ext ?_)
  simp only [step, ascii, e, utf8Size_ofUInt8 hb]
  rfl

/-- **Refinement of `next?`.** ASCII is decoded inline. -/
@[inline]
def nextFast? (c : Cursor s) : Option (Char × Cursor s) :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    if hb : s.bytes.uget c.pos hlt < 0x80 then some (Char.ofUInt8 (s.bytes.uget c.pos hlt), c.ascii hlt hb)
    else some (c.step hlt)
  else none

theorem next?_ascii (c : Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : s.bytes[c.pos.toNat] < 0x80) :
    c.next? = some (Char.ofUInt8 s.bytes[c.pos.toNat], c.ascii h hb) := by
  unfold next?
  split
  · rw [step_of_lt c _ hb]
  · exact absurd (USize.lt_iff_toNat_lt.mpr (trans h s.toNat_usize)) ‹_›

@[csimp]
theorem next?_eq_nextFast? : @next? = @nextFast? := by
  funext s c
  unfold nextFast?
  split
  · dsimp only
    split
    · exact c.next?_ascii _ ‹_›
    · unfold next?; split
      · rfl
      · contradiction
  · unfold next?; split
    · contradiction
    · rfl

theorem next?_eq_some {c d : Cursor s} {ch : Char} (h : c.next? = some (ch, d)) :
    s.bytes.utf8DecodeChar? c.pos.toNat = some ch ∧ d.pos.toNat = c.pos.toNat + ch.utf8Size := by
  unfold next? at h
  split at h
  · rename_i hlt
    cases h
    have hd : s.bytes.utf8DecodeChar? c.pos.toNat = some (c.step (c.lt_of_lt_usize hlt)).1 := by
      simp [step, ByteArray.utf8DecodeChar]
    exact ⟨hd, toNat_add_of_le s.small (ByteArray.le_size_of_utf8DecodeChar?_eq_some hd)⟩
  · cases h

theorem next?_eq_none {c : Cursor s} (h : c.next? = none) : s.bytes.size ≤ c.pos.toNat := by
  unfold next? at h
  split at h
  · cases h
  · rename_i hlt
    exact Nat.le_of_not_lt fun h' => hlt (USize.lt_iff_toNat_lt.mpr (trans h' s.toNat_usize))

/-- The characters from the cursor on. -/
def toList (c : Cursor s) : List Char :=
  match _h : c.next? with
  | none => []
  | some (ch, d) => ch :: toList d
termination_by s.bytes.size - c.pos.toNat
decreasing_by
  have ⟨hd, e⟩ := next?_eq_some _h
  have := ch.utf8Size_pos
  have := ByteArray.le_size_of_utf8DecodeChar?_eq_some hd
  omega

instance : FiniteStream (Cursor s) Char where
  next?
  toList
  toList_eq c := by
    rw [toList]
    split <;> rename_i h <;> rw [h]

end Cursor

end Utf8
