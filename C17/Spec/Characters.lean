/-- §6.4p3  *white-space characters*:
space, horizontal tab, new-line, vertical tab, and form-feed.
-/
def WhiteSpace (c : Char) : Prop := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\x0B' ∨ c = '\x0C'
recall Char.isWhitespace

/-- §6.4.2.1p1  *digit*: one of
```text
0 1 2 3 4 5 6 7 8 9
```
-/
def Digit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'
recall Char.isDigit

/-- §6.4.4.1p1  *octal-digit*: one of
```text
0 1 2 3 4 5 6 7
```
-/
def OctalDigit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '7'

/-- §6.4.4.1p1  *hexadecimal-digit*: one of
```text
0 1 2 3 4 5 6 7 8 9
a b c d e f
A B C D E F
```
-/
def HexadecimalDigit (c : Char) : Prop := Digit c ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F')
recall Char.isHexDigit

instance : DecidablePred WhiteSpace := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred Digit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred OctalDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred HexadecimalDigit := fun _ => inferInstanceAs (Decidable (_ ∨ _))
example c : decide (Digit c) = c.isDigit := rfl
example c : decide (OctalDigit c) = ('0' <= c && c <= '7') := rfl
example c : decide (HexadecimalDigit c) = c.isHexDigit := (Bool.or_assoc ..).symm
