import C17.Impl.PreprocessingTokenLexer
import C17.Impl.ByteArray
import C17.Impl.Iter

/-! # Examples: preprocessing tokens, from the standard -/

open FiniteStream Lexer

/-! ## Examples -/

section Examples
open PreprocessingToken

-- 6.4p5, EXAMPLE 1: pp-numbers, whether or not they are valid constants
example : PreprocessingToken false "1Ex".toList := by decide +kernel
example : PreprocessingToken false "1E1".toList := by decide +kernel
-- **DD 6.4.4.4p8** `Behavior.invalidEscape`: `'\q'` is no character constant
example : ¬PreprocessingToken false "'\\q'".toList := by decide +kernel
-- 6.10.9p2, EXAMPLE: a header name where header names are recognized, else nothing
example : PreprocessingToken true "\"..\\listing.dir\"".toList := by decide +kernel
example : ¬PreprocessingToken false "\"..\\listing.dir\"".toList := by decide +kernel
-- **DD 6.4p4** `Behavior.longestOverHeader`: the longer string literal, not the header name `"a\"`
#guard ((lexeme? true "\"a\\\"b\"".chars).map Lexeme.text) == some "\"a\\\"b\"".toList

-- tokens as positions, on characters of a `String` or bytes of a `ByteArray`
#guard (lexeme? false "x+++++y".chars).map (·.offset) == some 1
#guard ((lexeme? false "++++y".chars).map Lexeme.text) == some "++".toList
#guard (match "0x1fULL+1".toUTF8.cursor? with
  | some c => (lexeme? false c).map Lexeme.text | none => none) == some "0x1fULL".toList
#guard (match "<a.h>".toUTF8.cursor? with
  | some c => ((lexeme? true c).map (·.offset), (lexeme? false c).map (·.offset)) | none => (none, none))
  == (some 5, some 1)

end Examples
