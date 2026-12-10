module

public import C17.Spec.Characters
public import C17.Spec.Grammar

@[expose] public section

/-! # Integer constants (6.4.4.1) -/

def NonzeroDigit (c : Char) : Prop := '1' ≤ c ∧ c ≤ '9'
inductive DecimalConstant : List Char → Prop
  | nonzero d : NonzeroDigit d → DecimalConstant [d]
  | tail s d : DecimalConstant s → Digit d → DecimalConstant (s ++ [d])

inductive OctalConstant : List Char → Prop
  | zero : OctalConstant ['0']
  | tail s d : OctalConstant s → OctalDigit d → OctalConstant (s ++ [d])

def IsX (c : Char) : Prop := c = 'x' ∨ c = 'X'
inductive HexadecimalConstant : List Char → Prop
  | head x d : IsX x → HexadecimalDigit d → HexadecimalConstant ['0', x, d]
  | tail s d : HexadecimalConstant s → HexadecimalDigit d → HexadecimalConstant (s ++ [d])

def UnsignedSuffix (c : Char) : Prop := c = 'u' ∨ c = 'U'
def LongSuffix (c : Char) : Prop := c = 'l' ∨ c = 'L'
def LongLongSuffix (cc : Prod Char Char) : Prop := LongSuffix cc.fst ∧ cc.snd = cc.fst
inductive IntegerSuffix : List Char → Prop
  | unsigned_long u : UnsignedSuffix u → (l : Opt LongSuffix) → IntegerSuffix (u :: l)
  | unsigned_long_long u ll : UnsignedSuffix u → LongLongSuffix ll → IntegerSuffix (u :: ll)
  | long_unsigned l : LongSuffix l → (u : Opt UnsignedSuffix) → IntegerSuffix (l :: u)
  | long_long_unsigned ll : LongLongSuffix ll → (u : Opt UnsignedSuffix) → IntegerSuffix (ll ++ u)

inductive IntegerConstant : List Char → Prop
  | decimal dec : DecimalConstant dec → (s : Opt IntegerSuffix) → IntegerConstant (dec ++ s)
  | octal oct : OctalConstant oct → (s : Opt IntegerSuffix) → IntegerConstant (oct ++ s)
  | hexadecimal hex : HexadecimalConstant hex → (s : Opt IntegerSuffix) → IntegerConstant (hex ++ s)
