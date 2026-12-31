module

public import C17.Impl.NewLines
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
