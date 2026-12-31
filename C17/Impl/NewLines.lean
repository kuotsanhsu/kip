module

public import C17.Impl.Small

/-! # New-lines among bytes

Counted, for the physical line of a byte (`LineCounter`), or looked for (`hasNewLine`). That the
counts are right is in `C17.Proof.Lines`. -/

namespace countNewLines

/-- The new-lines among the bytes `i` to `k`, counted onto `n` in a byte. The loop has one exit and
tests no bound but `k`, so the C compiler makes it compare and add 32 bytes at a time (SSE2, NEON).
gcc finds the end of a line 16 bytes at a time (`search_line_fast`), clang's line table 8 bytes. -/
def block (a : ByteArray) {k : USize} (hk : k ≤ a.usize) (i : USize) (n : UInt8) : UInt8 :=
  if h : i < k then
    block a hk (i + 1) (n + (a.uget i (ByteArray.lt_of_lt_usize $ USize.lt_of_lt_of_le h hk) == 10).toUInt8)
  else n
termination_by k.toNat - i.toNat
decreasing_by
  exact Nat.sub_lt_of_eq_add (USize.lt_iff_toNat_lt.mp h) Nat.one_pos (USize.toNat_succ_of_lt_usize h)

/-- Where the block at `i` ends: 224 bytes on, whose new-lines a byte can count, or at `j`. -/
@[inline]
def blockEnd (i j : USize) (h : i < j) : { k // i < k ∧ k ≤ j ∧ k.toNat - i.toNat ≤ 224 } :=
  have h' := USize.lt_iff_toNat_lt.mp h
  have hk : j - i ≤ 224 ↔ j.toNat - i.toNat ≤ 224 :=
    USize.le_iff_toNat_le.trans $ iff_of_eq $ congr
      (congrArg Nat.le $ USize.toNat_sub_of_le j i $ USize.le_of_lt h) (USize.toNat_ofNat_of_lt_32 (by decide))
  if hk' : j - i ≤ 224 then ⟨j, h, USize.le_refl j, hk.mp hk'⟩
  else
    have hk := Nat.lt_of_not_le (hk' ∘ hk.mpr)
    have := USize.toNat_lt_size j
    have e : (i + 224).toNat = i.toNat + 224 := USize.toNat_add_of_lt (n := 224) (by omega)
    ⟨i + 224, USize.lt_iff_toNat_lt.mpr (by omega), USize.le_iff_toNat_le.mpr (by omega), by omega⟩

/-- Block after block. -/
def go (a : ByteArray) {j : USize} (hj : j ≤ a.usize) (i : USize) (n : Nat) : Nat :=
  if h : i < j then
    let ⟨k, hk⟩ := blockEnd i j h
    go a hj k (n + (block a (USize.le_trans hk.right.left hj) i 0).toNat)
  else n
termination_by j.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp hk.left
  have := USize.lt_iff_toNat_lt.mp h
  omega

end countNewLines

/-- The new-lines among the bytes `i` to `j` of `a`, counted onto `n`. -/
@[inline]
public
def countNewLines (a : ByteArray) (i j : USize) (n : Nat) : Nat :=
  if h : j ≤ a.usize then countNewLines.go a h i n else countNewLines.go a (USize.le_refl _) i n

/-- A running count of physical lines: the line (from 0) of the byte at `offset`. -/
public
structure LineCounter where
  offset : USize := 0
  line : Nat := 0

/-- Move the counter forward to `offset`, counting the new-lines passed. -/
@[expose, inline]
public
def LineCounter.advance (a : ByteArray) (c : LineCounter) (offset : USize) : LineCounter :=
  ⟨offset, countNewLines a c.offset offset c.line⟩

/-- Whether a byte of `a` from `i` up to `j` is a new-line. The first test is made where it is asked:
half of the white space that the scan loops ask about is empty. -/
@[inline]
public
def hasNewLine (a : ByteArray) (i j : USize) : Bool := i < j && go i
where
  go (i : USize) : Bool :=
    if h : i < j ∧ i < a.usize then a.uget i (ByteArray.lt_of_lt_usize h.right) == 10 || go (i + 1) else false
  termination_by j.toNat - i.toNat
  decreasing_by exact Nat.sub_lt_of_eq_add (USize.lt_iff_toNat_lt.mp h.left) Nat.one_pos (USize.toNat_succ_of_lt_usize h.left)
