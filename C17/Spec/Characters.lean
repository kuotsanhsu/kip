module

/-- §6.4p3  *white-space characters*:
space, horizontal tab, new-line, vertical tab, and form-feed.
-/
public
inductive WhiteSpace : Char → Prop
  | space : WhiteSpace ' '
  | horizontalTab : WhiteSpace '\t'
  | newLine : WhiteSpace '\n'
  | verticalTab : WhiteSpace '\x0B'
  | formFeed : WhiteSpace '\x0C'
recall Char.isWhitespace

/-- §6.4.2.1p1  *digit*: one of
```text
0 1 2 3 4 5 6 7 8 9
```
-/
@[expose]
public
def Digit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'
recall Char.isDigit

/-- §6.4.4.1p1  *octal-digit*: one of
```text
0 1 2 3 4 5 6 7
```
-/
@[expose]
public
def OctalDigit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '7'

/-- §6.4.4.1p1  *hexadecimal-digit*: one of
```text
0 1 2 3 4 5 6 7 8 9
a b c d e f
A B C D E F
```
-/
public
inductive HexadecimalDigit (c : Char) : Prop
  | digit : Digit c → HexadecimalDigit c
  | lower : 'a' ≤ c ∧ c ≤ 'f' → HexadecimalDigit c
  | upper : 'A' ≤ c ∧ c ≤ 'F' → HexadecimalDigit c
recall Char.isHexDigit
