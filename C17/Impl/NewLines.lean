module

public import C17.Impl.Blocks
import C17.Data.Nat
import C17.Data.USize
import C17.Impl.Small

/-! # New-lines among bytes

Counted, for the physical line of a byte (`LineCounter`), or looked for (`hasNewLine`). That the
counts are right is in `C17.Proof.Lines`. -/

/-- Block after block: a byte can count the new-lines of one. -/
def countNewLines.go (a : ByteArray) {j : USize} (hj : j ≤ a.usize) (i : USize) (n : Nat) : Nat :=
  if h : i < j then
    let ⟨k, hk⟩ := ByteArray.blockEnd i j h
    go a hj k (n + (a.foldBlock (fun n b => n + (b == 10).toUInt8) (USize.le_trans hk.right.left hj) i 0).toNat)
  else n
termination_by j.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp hk.left
  have := USize.lt_iff_toNat_lt.mp h
  omega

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
