import C17.Impl.IntegerConstantLexer
import C17.Impl.ByteArray
import C17.Impl.Iter

/-! # Examples: integer constants, and their lexer on strings and bytes -/

open FiniteStream

namespace IntegerConstant

theorem accepts_chars (s : String) : accepts s.chars ↔ IntegerConstant s.toList :=
  String.toList_chars (s := s) ▸ Lexer.accepts_iff lex s.chars

theorem accepts_bytes (a : ByteArray) (h : a.size < USize.size) :
    accepts (ByteArray.Cursor.start a h) ↔ IntegerConstant (a.data.toList.map Char.ofUInt8) :=
  ByteArray.Cursor.toList_start h ▸ Lexer.accepts_iff lex (ByteArray.Cursor.start a h)

end IntegerConstant

/-! ## Examples -/

section Examples
open IntegerConstant

#guard (lex.run "0x1fULL+1".chars).map toList == some ['+', '1']
#guard (lex.run "0xg".chars).map toList == some ['x', 'g']  -- `0x` backs up to the octal `0`
#guard lex.run ['1', '2', 'l', 'L', 'u'] == some ['L', 'u']  -- `lL` is not a suffix
#guard (lex.run "u1".chars).isNone
#guard lex.accepts "0777llu".chars
#guard !lex.accepts "0779".chars
#guard ((lexeme? "0x1fULL+1".chars).map Lexeme.text) == some "0x1fULL".toList
#guard ((lexeme? "0x1fULL+1".chars).map (·.offset)) == some 7
#guard decide (IntegerConstant "0777llu".toList)
#guard !decide (IntegerConstant "0779".toList)
#guard decide (IntegerConstant (toList "0x1fULL".chars))
#guard decide (IntegerConstant ['1', 'u'])

/-- The start of a string's UTF-8 bytes, for checking the byte cursor. -/
abbrev bytes (s : String) : Option (ByteArray.Cursor s.toUTF8) := s.toUTF8.cursor?

#guard (bytes "0x1fULL").map accepts == some true
#guard (bytes "0779").map accepts == some false
#guard (match bytes "0x1fULL+1" with | some c => (lexeme? c).map (·.offset) | none => none) == some 7
#guard (match bytes "0x1fULL+1" with | some c => (lexeme? c).map Lexeme.text | none => none) ==
  some "0x1fULL".toList
#guard ((bytes "12lLu").bind lex.run).map toList == some ['L', 'u']

example : IntegerConstant "0x1fULL".toList := by decide +kernel
example : ¬IntegerConstant "08".toList := by decide +kernel

end Examples
