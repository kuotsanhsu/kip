module

public import C17.Spec.Identifier

@[expose] public section

/-! # Character constants (6.4.4.4) and string literals (6.4.5)

Phase-7-reusable lexical grammar for escape sequences, character constants, and string literals. -/

/-- `simple-escape-sequence: one of \' \" \? \\ \a \b \f \n \r \t \v` -/
def SimpleEscapeSequence (w : List Char) : Prop :=
  ∃ c ∈ ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v'], w = ['\\', c]

/-- **DD 6.4.4.4p7** `Behavior.escapeDigits`. -/
inductive OctalEscapeSequence : List Char → Prop
  | one a : OctalDigit a → OctalEscapeSequence ['\\', a]
  | two a b : OctalDigit a → OctalDigit b → OctalEscapeSequence ['\\', a, b]
  | three a b c : OctalDigit a → OctalDigit b → OctalDigit c → OctalEscapeSequence ['\\', a, b, c]

/-- **DD 6.4.4.4p7** `Behavior.escapeDigits`. -/
inductive HexadecimalEscapeSequence : List Char → Prop
  | head d : HexadecimalDigit d → HexadecimalEscapeSequence ['\\', 'x', d]
  | tail s d : HexadecimalEscapeSequence s → HexadecimalDigit d →
      HexadecimalEscapeSequence (s ++ [d])

/-- **DD 6.4.4.4p8 (footnote 78)** `Behavior.invalidEscape`. -/
inductive EscapeSequence : List Char → Prop
  | simple w : SimpleEscapeSequence w → EscapeSequence w
  | octal w : OctalEscapeSequence w → EscapeSequence w
  | hex w : HexadecimalEscapeSequence w → EscapeSequence w
  | ucn w : UniversalCharacterName w → EscapeSequence w

/-- `c-char`: any member of the source character set except `'`, `\`, or `\n`; or an escape sequence. -/
def CChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

/-- `' c-char-sequence '`, `L'...'`, `u'...'`, `U'...'` (**DD 6.4.4.4p1** `Behavior.noU8CharacterConstant`). -/
inductive CharacterConstant : List Char → Prop
  | mk (p : Opt fun c => c = 'L' ∨ c = 'u' ∨ c = 'U') s : Plus CChar s →
      CharacterConstant (p ++ '\'' :: (s ++ ['\'']))

inductive EncodingPrefix : List Char → Prop
  | u8 : EncodingPrefix ['u', '8']
  | u : EncodingPrefix ['u']
  | U : EncodingPrefix ['U']
  | L : EncodingPrefix ['L']

/-- `s-char`: any member of the source character set except `"`, `\`, or `\n`; or an escape sequence. -/
def SChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

inductive StringLiteral : List Char → Prop
  | mk (p : Opt EncodingPrefix) (s : Opt (Plus SChar)) : StringLiteral (p ++ '"' :: (s ++ ['"']))
