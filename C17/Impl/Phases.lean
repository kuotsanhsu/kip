module

public import C17.Impl.Utf8
public import C17.Impl.Trigraph
public import C17.Impl.Splice

/-! # Translation phases 1 to 3 over a file's bytes

The file's bytes are checked as UTF-8 once (`Utf8.Source.check`, which stops at the first byte
that starts no character), then read as one pull-based stream:

* phase 1: `Utf8.Cursor` decodes characters, and `Trigraphs` replaces trigraph sequences;
* phase 2: `Splices` deletes backslash–new-line pairs;
* phase 3: `FiniteStream.Phase3` reads white space, then a comment or a preprocessing token; over
  these streams it runs as the proved fast path of `C17.Impl.FastPath`.

Every layer's positions are the layer below's, down to the byte offset in the file
(`ByteOffset`), so a lexeme's position is also its place in the file, and its physical line is
counted from the bytes (`LineCounter`) — with no map from logical to physical positions to keep. -/

namespace FiniteStream

/-- Streams that know their offset in the file's bytes. -/
public
class ByteOffset (ρ : Type) where
  byteOffset : ρ → USize

export ByteOffset (byteOffset)

public
instance {s : Utf8.Source} : ByteOffset (Utf8.Cursor s) := ⟨Utf8.Cursor.pos⟩
public
instance {ρ} [ByteOffset ρ] : ByteOffset (Trigraphs ρ) := ⟨fun t => byteOffset t.inner⟩
public
instance {ρ} [ByteOffset ρ] : ByteOffset (Splices ρ) := ⟨fun t => byteOffset t.inner⟩

end FiniteStream

/-! ## Physical lines -/

/-- The new-lines among the bytes `i` to `j` of `a`, counted with `USize` indices. -/
@[expose]
public
def countNewLines (a : ByteArray) (i j : USize) (n : Nat) : Nat :=
  if h : i < j ∧ i < a.usize then
    countNewLines a (i + 1) j (if a.uget i (ByteArray.lt_of_lt_usize h.right) = 10 then n + 1 else n)
  else n
termination_by j.toNat - i.toNat
decreasing_by
  exact Nat.sub_lt_of_eq_add (USize.lt_iff_toNat_lt.mp h.left) Nat.one_pos
    (USize.toNat_succ_of_lt_usize h.left)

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

/-! ## The stream -/

namespace FiniteStream

/-- Phases 1 and 2 over a validated source. -/
public
abbrev Phase2 (s : Utf8.Source) := Splices (Trigraphs (Utf8.Cursor s))

@[expose, inline]
public
def Phase2.start (s : Utf8.Source) : Phase2 s := ⟨⟨.start s⟩⟩

public
theorem Phase2.toList_start (s : Utf8.Source) :
    toList (Phase2.start s) = splices (trigraphs (toList (Utf8.Cursor.start s))) := rfl

end FiniteStream
