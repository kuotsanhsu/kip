/-! # Character classes

The character classes that more than one kind of lexical element uses. -/

/-- The white-space characters that can separate preprocessing tokens (6.4p3): space, horizontal
tab, new-line, vertical tab, and form-feed. -/
def WhiteSpace (c : Char) : Prop := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\x0B' ∨ c = '\x0C'

recall Char.isDigit
/-- digit (6.4.2.1) -/
def Digit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- octal-digit (6.4.4.1) -/
def OctalDigit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '7'

recall Char.isHexDigit
/-- hexadecimal-digit (6.4.4.1) -/
def HexadecimalDigit (c : Char) : Prop := Digit c ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F')

instance : DecidablePred WhiteSpace := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred Digit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred OctalDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred HexadecimalDigit := fun _ => inferInstanceAs (Decidable (_ ∨ _))
