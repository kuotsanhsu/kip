module

import C17.Data.Nat
import C17.Data.USize
import C17.Impl.Small

/-! # Folds over blocks of bytes

A fold over the bytes of a block, in a byte. The loop has one exit, tests nothing but the end of the
block and carries nothing but bytes, so the C compiler makes it work on 32 bytes at a time (SSE2,
NEON): new-lines are counted (`countNewLines`) and ASCII is recognized (`Utf8.firstErrorFast`) at
less than half an instruction a byte. gcc finds the end of a line 16 bytes at a time
(`search_line_fast`), clang's line table 8 bytes.

Nothing in Lean asks for that. Core has no vector types, and no attribute reaches the C compiler, which
sees a `goto` where its loop pragmas want a `for`. What is proved holds either way; that the loops are
still vectorized, `c17bench ir --check` asks the C compiler. -/

namespace ByteArray

/-- `f` over the bytes `i` to `k`, from `n`. -/
@[specialize f]
public
def foldBlock (f : UInt8 → UInt8 → UInt8) (a : ByteArray) {k : USize} (hk : k ≤ a.usize)
    (i : USize) (n : UInt8) : UInt8 :=
  if h : i < k then
    foldBlock f a hk (i + 1) $ f n $ a.uget i $ lt_of_lt_usize $ USize.lt_of_lt_of_le h hk
  else n
termination_by k.toNat - i.toNat
decreasing_by exact Nat.sub_lt_of_eq_add (USize.lt_iff_toNat_lt.mp h) Nat.one_pos (USize.toNat_succ_of_lt_usize h)

/-- The bytes `i` to `k`. -/
@[expose]
public
def block (a : ByteArray) (i k : Nat) : List UInt8 := (a.data.toList.drop i).take (k - i)

public
theorem block_of_le {a : ByteArray} {i k : Nat} (h : k ≤ i) : a.block i k = [] := by
  simp [block, Nat.sub_eq_zero_of_le h]

public
theorem block_of_lt {a : ByteArray} {i k : Nat} (h : i < k) (hi : i < a.size) :
    a.block i k = a[i] :: a.block (i + 1) k := by
  simp [block, List.drop_eq_getElem_cons (l := a.data.toList) (i := i) (by simpa using hi),
    List.take_cons (Nat.sub_pos_of_lt h), getElem_eq_getElem_data, Nat.sub_sub]

public
theorem foldBlock_eq {f a} {k : USize} (hk : k ≤ a.usize) (i : USize) (n : UInt8) :
    foldBlock f a hk i n = (a.block i.toNat k.toNat).foldl f n := by
  rw [foldBlock]
  split
  next h =>
    have hi := lt_of_lt_usize $ USize.lt_of_lt_of_le h hk
    rw [foldBlock_eq, block_of_lt (USize.lt_iff_toNat_lt.mp h) hi, USize.toNat_succ_of_lt_usize h]
    rfl
  next h => rw [block_of_le (Nat.le_of_not_lt $ h ∘ USize.lt_iff_toNat_lt.mpr)]; rfl
termination_by k.toNat - i.toNat
decreasing_by
  exact Nat.sub_lt_of_eq_add (USize.lt_iff_toNat_lt.mp ‹_›) Nat.one_pos (USize.toNat_succ_of_lt_usize ‹i < k›)

/-- Where the block at `i` ends: 128 bytes on, or at `j`. -/
@[inline]
public
def blockEnd (i j : USize) (h : i < j) : { k // i < k ∧ k ≤ j ∧ k.toNat - i.toNat ≤ 128 } :=
  have h' := USize.lt_iff_toNat_lt.mp h
  have hk : j - i ≤ 128 ↔ j.toNat - i.toNat ≤ 128 :=
    USize.le_iff_toNat_le.trans $ iff_of_eq $ congr
      (congrArg Nat.le $ USize.toNat_sub_of_le j i $ USize.le_of_lt h) (USize.toNat_ofNat_of_lt_32 (by decide))
  if hk' : j - i ≤ 128 then ⟨j, h, USize.le_refl j, hk.mp hk'⟩
  else
    have hk := Nat.lt_of_not_le (hk' ∘ hk.mpr)
    have := USize.toNat_lt_size j
    have e : (i + 128).toNat = i.toNat + 128 := USize.toNat_add_of_lt (n := 128) (by omega)
    ⟨i + 128, USize.lt_iff_toNat_lt.mpr (by omega), USize.le_iff_toNat_le.mpr (by omega), by omega⟩

end ByteArray
