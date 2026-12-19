module

public import C17.Spec.Characters
public import C17.Spec.Grammar

/-! # Integer constants (6.4.4.1) -/

/-- §6.4.4.1p1  *nonzero-digit*: one of
```text
1 2 3 4 5 6 7 8 9
```
-/
@[expose]
public
def NonzeroDigit (c : Char) : Prop := '1' ≤ c ∧ c ≤ '9'

/-- §6.4.4.1p1  *decimal-constant*:
```text
nonzero-digit
decimal-constant digit
```
-/
public
inductive DecimalConstant : List Char → Prop
  | nonzero d : NonzeroDigit d → DecimalConstant [d]
  | tail s d : DecimalConstant s → Digit d → DecimalConstant (s ++ [d])

/-- §6.4.4.1p1  *octal-constant*:
```text
0
octal-constant octal-digit
```
-/
public
inductive OctalConstant : List Char → Prop
  | zero : OctalConstant ['0']
  | tail s d : OctalConstant s → OctalDigit d → OctalConstant (s ++ [d])

/-- §6.4.4.1p1  *hexadecimal-prefix*: one of
```text
0x 0X
```
`IsX` is its second character.
-/
@[expose]
public
def IsX (c : Char) : Prop := c = 'x' ∨ c = 'X'

/-- §6.4.4.1p1  *hexadecimal-constant*:
```text
hexadecimal-prefix hexadecimal-digit
hexadecimal-constant hexadecimal-digit
```
-/
public
inductive HexadecimalConstant : List Char → Prop
  | head x d : IsX x → HexadecimalDigit d → HexadecimalConstant ['0', x, d]
  | tail s d : HexadecimalConstant s → HexadecimalDigit d → HexadecimalConstant (s ++ [d])

/-- §6.4.4.1p1  *unsigned-suffix*: one of
```text
u U
```
-/
@[expose]
public
def UnsignedSuffix (c : Char) : Prop := c = 'u' ∨ c = 'U'

/-- §6.4.4.1p1  *long-suffix*: one of
```text
l L
```
-/
@[expose]
public
def LongSuffix (c : Char) : Prop := c = 'l' ∨ c = 'L'

/-- §6.4.4.1p1  *long-long-suffix*: one of
```text
ll LL
```
The same long suffix twice: `lL` is none.
-/
@[expose]
public
def LongLongSuffix (cc : Prod Char Char) : Prop := LongSuffix cc.fst ∧ cc.snd = cc.fst

/-- §6.4.4.1p1  *integer-suffix*:
```text
unsigned-suffix long-suffixₒₚₜ
unsigned-suffix long-long-suffix
long-suffix unsigned-suffixₒₚₜ
long-long-suffix unsigned-suffixₒₚₜ
```
-/
public
inductive IntegerSuffix : List Char → Prop
  | unsigned_long u : UnsignedSuffix u → (l : Opt LongSuffix) → IntegerSuffix (u :: l)
  | unsigned_long_long u ll : UnsignedSuffix u → LongLongSuffix ll → IntegerSuffix (u :: ll)
  | long_unsigned l : LongSuffix l → (u : Opt UnsignedSuffix) → IntegerSuffix (l :: u)
  | long_long_unsigned ll : LongLongSuffix ll → (u : Opt UnsignedSuffix) →
      IntegerSuffix (ll ++ u)

/-- §6.4.4.1p1  *integer-constant*:
```text
decimal-constant integer-suffixₒₚₜ
octal-constant integer-suffixₒₚₜ
hexadecimal-constant integer-suffixₒₚₜ
```
-/
public
inductive IntegerConstant : List Char → Prop
  | decimal dec : DecimalConstant dec → (s : Opt IntegerSuffix) → IntegerConstant (dec ++ s)
  | octal oct : OctalConstant oct → (s : Opt IntegerSuffix) → IntegerConstant (oct ++ s)
  | hexadecimal hex : HexadecimalConstant hex → (s : Opt IntegerSuffix) →
      IntegerConstant (hex ++ s)
