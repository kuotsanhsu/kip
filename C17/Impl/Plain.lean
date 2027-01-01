module

/-! # Plain byte predicates, for the fast path

The predicates that the readers of `C17.Impl.FastPath` run. What they say of characters is in
`Plain.Classes`, and of the automaton of preprocessing tokens in `Plain.Token`. -/

namespace Plain

/-- ASCII, not `?`, not `\`. -/
@[expose, inline]
public
def isPlain (b : UInt8) : Bool := b < 0x80 && b != 0x3F && b != 0x5C
/-- Space, horizontal tab, new-line, vertical tab, form feed. -/
@[expose, inline]
public
def isSpace (b : UInt8) : Bool := b == 0x20 || b - 9 < 4
/-- A letter or `_`. -/
@[expose, inline]
public
def isNondigit (b : UInt8) : Bool := (b ||| 0x20) - 0x61 < 26 || b == 0x5F
/-- A decimal digit. -/
@[expose, inline]
public
def isDigit (b : UInt8) : Bool := b - 0x30 < 10
/-- What continues an identifier of plain bytes. -/
@[expose, inline]
public
def isIdent (b : UInt8) : Bool := isNondigit b || isDigit b
/-- What continues a preprocessing number of plain bytes, but for a sign. -/
@[expose, inline]
public
def isNumber (b : UInt8) : Bool := isIdent b || b == 0x2E
/-- A quote. -/
@[expose, inline]
public
def isQuote (b : UInt8) : Bool := b == 0x27 || b == 0x22
/-- Where an identifier may stop: at a plain byte, but not a quote. -/
@[expose, inline]
public
def identStop (b : UInt8) : Bool := isPlain b && !isQuote b
/-- Where a preprocessing number may stop: at a plain byte, but not a sign. -/
@[expose, inline]
public
def numberStop (b : UInt8) : Bool := isPlain b && b != 0x2B && b != 0x2D

/-- A punctuator's first byte, from which only punctuators start: not `.` (which may start a
number), not `<` (which may start a header name), not `/` (which may start a comment), not `?`. -/
@[expose, inline]
public
def isPunct (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x2D | 0x2B | 0x26 | 0x2A | 0x7E | 0x21 | 0x25
  | 0x3E | 0x5E | 0x7C | 0x3A | 0x3B | 0x3D | 0x2C | 0x23 => true
  | _ => false

/-- A punctuator that no punctuator continues: `[ ] ( ) { } ~ , ;`. -/
@[expose, inline]
public
def isSolo (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x7E | 0x2C | 0x3B => true
  | _ => false

/-- A character of a string literal that needs no escape, and is plain: not `"`, not new-line. -/
@[expose, inline]
public
def isSChar (b : UInt8) : Bool := isPlain b && b != 0x22 && b != 0x0A
/-- A character of a character constant that needs no escape, and is plain: not `'`, not
new-line. -/
@[expose, inline]
public
def isCChar (b : UInt8) : Bool := isPlain b && b != 0x27 && b != 0x0A
/-- A character of a line comment, and plain: not new-line. -/
@[expose, inline]
public
def isLineChar (b : UInt8) : Bool := isPlain b && b != 0x0A

/-- What may continue a punctuator: each second character of one, and a few more. -/
@[expose, inline]
public
def isPunctCont (b : UInt8) : Bool :=
  match b with
  | 0x2D | 0x3E | 0x2B | 0x26 | 0x3D | 0x2A | 0x2F | 0x25 | 0x3C | 0x5E | 0x7C | 0x3A | 0x23
  | 0x2E => true
  | _ => false

/-- Where a punctuator of one byte may stop, other than `.` and `<`. -/
@[expose, inline]
public
def punctStop (b : UInt8) : Bool := isPlain b && !isPunctCont b
/-- Where `.` may stop: at neither a digit nor another `.`. -/
@[expose, inline]
public
def dotStop (b : UInt8) : Bool := isPlain b && !isDigit b && b != 0x2E
/-- Where `<` may stop: at none of `=`, `<`, `:` and `%`. -/
@[expose, inline]
public
def ltStop (b : UInt8) : Bool := isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25
/-- Where `<<` may stop: not at `=`. -/
@[expose, inline]
public
def ltLtStop (b : UInt8) : Bool := isPlain b && b != 0x3D

/-- The bytes `a` of the punctuators `a=` that no punctuator continues. -/
@[expose, inline]
public
def isEqMax (a : UInt8) : Bool :=
  a == 0x3E || a == 0x3D || a == 0x21 || a == 0x2A || a == 0x25 || a == 0x2B || a == 0x2D ||
    a == 0x26 || a == 0x5E || a == 0x7C
/-- The bytes `a` of the punctuators `a>` that no punctuator continues. -/
@[expose, inline]
public
def isGtMax (a : UInt8) : Bool := a == 0x2D || a == 0x3A || a == 0x25
/-- The bytes `a` of the punctuators `aa` that no punctuator continues. -/
@[expose, inline]
public
def isTwiceMax (a : UInt8) : Bool :=
  a == 0x2B || a == 0x2D || a == 0x26 || a == 0x7C || a == 0x23

/-- The punctuators `a b` of two characters that no punctuator continues. -/
@[expose, inline]
public
def isPunct2Max (a b : UInt8) : Bool :=
  (b == 0x3D && isEqMax a) || (b == 0x3E && isGtMax a) || (a == b && isTwiceMax a)

/-- A byte known by its value is plain, if the value is. -/
public
theorem plain_of_eq {b b' : UInt8} (h : b = b') (hb : isPlain b' := by decide) : isPlain b :=
  (congrArg isPlain h).trans hb

public
theorem not_slash {b b' : UInt8} (h : b = b') (hb : Char.ofUInt8 b' ≠ '/' := by decide) : Char.ofUInt8 b ≠ '/' :=
  h ▸ hb

/-- The character of a byte known by its value. -/
public
theorem char_of_eq {b b' : UInt8} {x : Char} (h : b = b') (hx : Char.ofUInt8 b' = x := by decide) :
    Char.ofUInt8 b = x :=
  (congrArg Char.ofUInt8 h).trans hx

end Plain
