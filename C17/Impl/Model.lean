module

public import C17.Impl.Phases
public import C17.Impl.Scanner

/-! # Phase 3 over phases 1 and 2, by the verified lexers

The specification that the fast path of `C17.Impl.FastPath` is proved equal to, and what it falls
back on: the white space and the lexeme at a position of `Phase2`, read by the verified lexers.
Compiling `element?` specializes all of them to these streams, the largest piece of code in the
program; in a file of its own, that code compiles while the fast path's proofs are checked. -/

namespace FiniteStream.Phase2

variable {s : Utf8.Source}

/-- **Specification**: the white space at `p`. -/
@[expose]
public
def space (p : Phase2 s) : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p

/-- **Specification**: the comment or preprocessing token at `p`. -/
@[expose]
public
def element? (header : Bool) (p : Phase2 s) : Option (Element header p) :=
  FiniteStream.element? header p

/-- Phase 3 by the verified lexers alone, compiled before the `@[csimp]` of `C17.Impl.FastPath`: to
measure against. -/
@[expose, instance_reducible]
public
def model : Phase3 (Phase2 s) := ⟨space, element?, fun _ _ => rfl⟩

end FiniteStream.Phase2
