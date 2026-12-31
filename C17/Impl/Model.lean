import C17.Impl.Phases
import C17.Impl.Scanner

/-! # Phase 3 over phases 1 and 2, by the verified lexers

The specification that the fast path of `C17.Impl.FastPath` is proved equal to, and what it falls
back on: the white space and the lexeme at a position of `Phase2`, read by the verified lexers.
Compiling `element?` specializes all of them to these streams, the largest piece of code in the
program; in a file of its own, that code compiles while the fast path's proofs are checked.

This file is not a module, and neither is anything that imports it. Before it specializes a
`@[specialize]` definition, the compiler lifts out of it each local function that takes the
stream's instance (`…._elam_N`): for instance the `runN` of a lexer that a combinator uses twice, as
`looseLiteral` uses `eq q`. Lean's module system exports such a function without its body, so a
module could not specialize it, and would pass the instance at run time, through a closure, for
every character the lexer reads. A file that is not a module sees every body. The automaton has no
such function, but the lexers of comments, header names and loose quotes do. Measured with
`c17bench instr`, as modules: `edge_undefined` +25%, `edge_quotes` +13%, `mix_comments` +10%,
`mix_code` +1.4%. -/

namespace FiniteStream.Phase2

variable {s : Utf8.Source}

/-- **Specification**: the white space at `p`. -/
def space (p : Phase2 s) : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p

/-- **Specification**: the comment or preprocessing token at `p`. -/
def element? (header : Bool) (p : Phase2 s) : Option (Element header p) :=
  FiniteStream.element? header p

/-- Phase 3 by the verified lexers alone, compiled before the `@[csimp]` of `C17.Impl.FastPath`: to
measure against. -/
@[instance_reducible]
def model : Phase3 (Phase2 s) := ⟨space, element?, fun _ _ => rfl⟩

end FiniteStream.Phase2
