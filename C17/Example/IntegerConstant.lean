import C17.Impl.IntegerConstantLexer
import C17.Impl.ByteArray
import C17.Impl.Iter

/-! # Examples: integer constants, and their lexer on strings and bytes -/

open FiniteStream

namespace IntegerConstant

theorem accepts_chars (s : String) : accepts s.chars ↔ IntegerConstant s.toList :=
  Eq.subst (motive := fun l => lex.accepts s.chars = true ↔ IntegerConstant l)
    (String.toList_chars (s := s)) (Lexer.accepts_iff lex s.chars)

theorem accepts_bytes (a : ByteArray.Small) :
    accepts (ByteArray.Cursor.start a) ↔ IntegerConstant (a.bytes.data.toList.map Char.ofUInt8) :=
  Eq.subst (motive := fun l => lex.accepts (ByteArray.Cursor.start a) = true ↔ IntegerConstant l)
    ByteArray.Cursor.toList_start (Lexer.accepts_iff lex (ByteArray.Cursor.start a))

end IntegerConstant

/-! ## Examples -/

section Examples
open IntegerConstant
open ByteArray (Cursor)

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

-- the byte cursor, on a string's UTF-8 bytes
#guard accepts (Cursor.start "0x1fULL".toSmall)
#guard !accepts (Cursor.start "0779".toSmall)
#guard (lexeme? (Cursor.start "0x1fULL+1".toSmall)).map (·.offset) == some 7
#guard (lexeme? (Cursor.start "0x1fULL+1".toSmall)).map Lexeme.text == some "0x1fULL".toList
#guard (lex.run (Cursor.start "12lLu".toSmall)).map toList == some ['L', 'u']

example : IntegerConstant "0x1fULL".toList := by decide +kernel
example : ¬IntegerConstant "08".toList := by decide +kernel

end Examples
