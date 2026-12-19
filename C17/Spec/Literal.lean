module

public import C17.Spec.Identifier

/-! # Character constants (6.4.4.4) and string literals (6.4.5)

The escape sequences, character constants and string literals of phase 3. Phase 7 reads the same
words to give them their values, so they stand on their own, apart from `PreprocessingToken`. -/

/-! ## Escape sequences (6.4.4.4) -/

/-- §6.4.4.4p1  *simple-escape-sequence*: one of
```text
\' \" \? \\
\a \b \f \n \r \t \v
```
-/
@[expose]
public
def SimpleEscapeSequence (w : List Char) : Prop :=
  ∃ c ∈ ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v'], w = ['\\', c]

/-- §6.4.4.4p1  *octal-escape-sequence*:
```text
\ octal-digit
\ octal-digit octal-digit
\ octal-digit octal-digit octal-digit
```

**DD 6.4.4.4p7** `Behavior.escapeDigits`: followed by more octal digits, this derives a
*c-char-sequence* in more than one way; the value takes the longest escape sequence.
-/
public
inductive OctalEscapeSequence : List Char → Prop
  | one a : OctalDigit a → OctalEscapeSequence ['\\', a]
  | two a b : OctalDigit a → OctalDigit b → OctalEscapeSequence ['\\', a, b]
  | three a b c : OctalDigit a → OctalDigit b → OctalDigit c → OctalEscapeSequence ['\\', a, b, c]

/-- §6.4.4.4p1  *hexadecimal-escape-sequence*:
```text
\x hexadecimal-digit
hexadecimal-escape-sequence hexadecimal-digit
```

**DD 6.4.4.4p7** `Behavior.escapeDigits`, as for `OctalEscapeSequence`.
-/
public
inductive HexadecimalEscapeSequence : List Char → Prop
  | head d : HexadecimalDigit d → HexadecimalEscapeSequence ['\\', 'x', d]
  | tail s d : HexadecimalEscapeSequence s → HexadecimalDigit d →
      HexadecimalEscapeSequence (s ++ [d])

/-- §6.4.4.4p1  *escape-sequence*:
```text
simple-escape-sequence
octal-escape-sequence
hexadecimal-escape-sequence
universal-character-name
```

**DD 6.4.4.4p8 (footnote 78)** `Behavior.invalidEscape`: a backslash followed by another
character is no escape sequence, so a character constant or string literal with one is no token;
its quote is a preprocessing token of the last kind (`Behavior.quoteOther`).
-/
public
inductive EscapeSequence : List Char → Prop
  | simple w : SimpleEscapeSequence w → EscapeSequence w
  | octal w : OctalEscapeSequence w → EscapeSequence w
  | hex w : HexadecimalEscapeSequence w → EscapeSequence w
  | ucn w : UniversalCharacterName w → EscapeSequence w

/-! ## Character constants (6.4.4.4) -/

/-- §6.4.4.4p1  *c-char*:
```text
any member of the source character set except
    the single-quote ', backslash \, or new-line character
escape-sequence
```
-/
@[expose]
public
def CChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

/-- §6.4.4.4p1  *character-constant*:
```text
' c-char-sequence '
L' c-char-sequence '
u' c-char-sequence '
U' c-char-sequence '
```
A *c-char-sequence* is `Plus CChar`.

**DD 6.4.4.4p1** `Behavior.noU8CharacterConstant`: C17 has no `u8` character constant, so `u8'x'`
is an identifier and a character constant.
-/
public
inductive CharacterConstant : List Char → Prop
  | mk (p : Opt fun c => c = 'L' ∨ c = 'u' ∨ c = 'U') s : Plus CChar s →
      CharacterConstant (p ++ '\'' :: (s ++ ['\'']))

/-! ## String literals (6.4.5) -/

/-- §6.4.5p1  *encoding-prefix*:
```text
u8
u
U
L
```
-/
public
inductive EncodingPrefix : List Char → Prop
  | u8 : EncodingPrefix ['u', '8']
  | u : EncodingPrefix ['u']
  | U : EncodingPrefix ['U']
  | L : EncodingPrefix ['L']

/-- §6.4.5p1  *s-char*:
```text
any member of the source character set except
    the double-quote ", backslash \, or new-line character
escape-sequence
```
-/
@[expose]
public
def SChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

/-- §6.4.5p1  *string-literal*:
```text
encoding-prefixₒₚₜ " s-char-sequenceₒₚₜ "
```
An *s-char-sequence* is `Plus SChar`.
-/
public
inductive StringLiteral : List Char → Prop
  | mk (p : Opt EncodingPrefix) (s : Opt (Plus SChar)) : StringLiteral (p ++ '"' :: (s ++ ['"']))
