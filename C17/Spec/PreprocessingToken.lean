module

public import C17.Spec.Characters
public import C17.Spec.Grammar

@[expose] public section

/-! # Preprocessing tokens (6.4, A.1)

The lexical grammar of preprocessing tokens, over logical source lines: the characters after
translation phases 1 and 2 (5.1.1.2), with end-of-line indicators mapped to new-line characters,
trigraph sequences replaced, and lines spliced. This is the syntax only. Where the standard leaves
behavior open, the definition says so with a tag from `Behavior` (**UB** undefined, **ID**
implementation-defined, **LS** locale-specific, **CV** constraint, **DD** deduced here):

* **ID 5.1.1.2p1, phase 1** `Behavior.sourceCharacters` and **LS 5.2.1p1**
  `Behavior.extendedCharacters`: every `Char` is a member of the source character set; those
  outside the basic character set are its extended characters. So a stray carriage return, which
  phase 1 should have mapped, is a preprocessing token of the last kind.
* **UB 5.1.1.2p1, phase 3** `Behavior.partialToken`, at `PreprocessingToken.other`.
* **DD 6.4p4** `Behavior.headerOverString` and `Behavior.longestOverHeader`, at
  `PreprocessingToken`: the choices among kinds that do not change which words are tokens. -/

/-! ## Universal character names (6.4.3) -/

inductive HexQuad : List Char → Prop
  | mk a b c d : HexadecimalDigit a → HexadecimalDigit b → HexadecimalDigit c →
      HexadecimalDigit d → HexQuad [a, b, c, d]

/-- **CV 6.4.3p2** `Behavior.ucnShortIdentifier`: which characters a universal character name may
name is a constraint, not syntax, so it is not checked here. -/
inductive UniversalCharacterName : List Char → Prop
  | u q : HexQuad q → UniversalCharacterName ('\\' :: 'u' :: q)
  | U q₁ q₂ : HexQuad q₁ → HexQuad q₂ → UniversalCharacterName ('\\' :: 'U' :: (q₁ ++ q₂))

/-! ## Identifiers (6.4.2.1) -/

def Nondigit (c : Char) : Prop := c = '_' ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')

/-- `identifier-nondigit`.

* **ID 6.4.2.1p1, 6.4.2.1p3** `Behavior.identifierCharacters`: there are no other
  implementation-defined characters: `$` and extended characters are tokens of the last kind, as
  in the example of 6.4.7p4.
* **UB 6.4.2.1p3** `Behavior.ucnInIdentifier`: universal character names outside Annex D.1, or
  from D.2 first, are syntax here; their behavior is undefined. -/
def IdentifierNondigit (w : List Char) : Prop := Single Nondigit w ∨ UniversalCharacterName w

inductive Identifier : List Char → Prop
  | nondigit n : IdentifierNondigit n → Identifier n
  | tail_nondigit s n : Identifier s → IdentifierNondigit n → Identifier (s ++ n)
  | tail_digit s d : Identifier s → Digit d → Identifier (s ++ [d])

/-! ## Preprocessing numbers (6.4.8) -/

/-- `sign` (6.4.4.2) -/
def Sign (c : Char) : Prop := c = '+' ∨ c = '-'

inductive PPNumber : List Char → Prop
  | digit d : Digit d → PPNumber [d]
  | dot_digit d : Digit d → PPNumber ['.', d]
  | tail_digit s d : PPNumber s → Digit d → PPNumber (s ++ [d])
  | tail_nondigit s n : PPNumber s → IdentifierNondigit n → PPNumber (s ++ n)
  /-- `pp-number e sign`, `pp-number E sign`, `pp-number p sign`, and `pp-number P sign` -/
  | tail_sign s e c : PPNumber s → (e = 'e' ∨ e = 'E' ∨ e = 'p' ∨ e = 'P') → Sign c →
      PPNumber (s ++ [e, c])
  | tail_dot s : PPNumber s → PPNumber (s ++ ['.'])

/-! ## Character constants (6.4.4.4) -/

/-- `simple-escape-sequence: one of \' \" \? \\ \a \b \f \n \r \t \v` -/
def SimpleEscapeSequence (w : List Char) : Prop :=
  ∃ c ∈ ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v'], w = ['\\', c]

/-- **DD 6.4.4.4p7** `Behavior.escapeDigits`: followed by more octal digits, this derives a
`c-char-sequence` in more than one way; the value takes the longest escape sequence. -/
inductive OctalEscapeSequence : List Char → Prop
  | one a : OctalDigit a → OctalEscapeSequence ['\\', a]
  | two a b : OctalDigit a → OctalDigit b → OctalEscapeSequence ['\\', a, b]
  | three a b c : OctalDigit a → OctalDigit b → OctalDigit c → OctalEscapeSequence ['\\', a, b, c]

/-- **DD 6.4.4.4p7** `Behavior.escapeDigits`, as for `OctalEscapeSequence`. -/
inductive HexadecimalEscapeSequence : List Char → Prop
  | head d : HexadecimalDigit d → HexadecimalEscapeSequence ['\\', 'x', d]
  | tail s d : HexadecimalEscapeSequence s → HexadecimalDigit d →
      HexadecimalEscapeSequence (s ++ [d])

/-- **DD 6.4.4.4p8 (footnote 78)** `Behavior.invalidEscape`: a backslash followed by another
character is no escape sequence, so a character constant or string literal with one is no token;
its quote is a preprocessing token of the last kind (`Behavior.quoteOther`). -/
def EscapeSequence (w : List Char) : Prop :=
  SimpleEscapeSequence w ∨ OctalEscapeSequence w ∨ HexadecimalEscapeSequence w ∨
    UniversalCharacterName w

/-- `c-char`: any member of the source character set except the single-quote `'`, backslash `\`,
or new-line character; or an escape sequence. -/
def CChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

/-- `' c-char-sequence '`, `L' c-char-sequence '`, `u' c-char-sequence '`, and
`U' c-char-sequence '`.

**DD 6.4.4.4p1** `Behavior.noU8CharacterConstant`: no `u8`, so `u8'x'` is an identifier and a
character constant. -/
inductive CharacterConstant : List Char → Prop
  | mk (p : Opt fun c => c = 'L' ∨ c = 'u' ∨ c = 'U') s : Plus CChar s →
      CharacterConstant (p ++ '\'' :: (s ++ ['\'']))

/-! ## String literals (6.4.5) -/

def EncodingPrefix (w : List Char) : Prop := w = ['u', '8'] ∨ w = ['u'] ∨ w = ['U'] ∨ w = ['L']

/-- `s-char`: any member of the source character set except the double-quote `"`, backslash `\`,
or new-line character; or an escape sequence. -/
def SChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

inductive StringLiteral : List Char → Prop
  | mk (p : Opt EncodingPrefix) (s : Opt (Plus SChar)) : StringLiteral (p ++ '"' :: (s ++ ['"']))

/-! ## Punctuators (6.4.6) -/

def punctuators : List String :=
  ["[", "]", "(", ")", "{", "}", ".", "->",
   "++", "--", "&", "*", "+", "-", "~", "!",
   "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "^", "|", "&&", "||",
   "?", ":", ";", "...",
   "=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|=",
   ",", "#", "##",
   "<:", ":>", "<%", "%>", "%:", "%:%:"]

/-- `punctuator: one of` the `punctuators`. -/
def Punctuator (w : List Char) : Prop := w ∈ punctuators.map String.toList

/-! ## Header names (6.4.7) -/

/-- `h-char`: any member of the source character set except the new-line character and `>` -/
def HChar (c : Char) : Prop := c ≠ '\n' ∧ c ≠ '>'

/-- `q-char`: any member of the source character set except the new-line character and `"` -/
def QChar (c : Char) : Prop := c ≠ '\n' ∧ c ≠ '"'

/-- `< h-char-sequence >` and `" q-char-sequence "`.

* **UB 6.4.7p3** `Behavior.headerNameCharacters`: `'`, `\`, `"`, `//` or `/*` within the angle
  brackets, or `'`, `\`, `//` or `/*` within the quotes.
* **DD 6.4.9p1, 6.4.7p3** `Behavior.commentInHeaderName`: `//` and `/*` within are part of the
  header name, not comments. -/
inductive HeaderName : List Char → Prop
  | angle s : Plus (Single HChar) s → HeaderName ('<' :: (s ++ ['>']))
  | quote s : Plus (Single QChar) s → HeaderName ('"' :: (s ++ ['"']))

/-! ## Preprocessing tokens (6.4) -/

/-- `preprocessing-token`, where header names are recognized only if `header`.

* **ID 6.4p4, 6.4.7p3** `Behavior.headerContext`: header names are recognized within `#include`
  directives, and in implementation-defined places within `#pragma` directives; whoever lexes
  says which, as `header`.
* **DD 6.4p4** `Behavior.headerOverString`: a word that is both a header name and a string literal
  is a header name; both constructors apply, and whoever reads the kind takes `header_name`.
* **DD 6.4p4** `Behavior.longestOverHeader`: the longest token comes first, so a header name never
  wins over a longer string literal. -/
inductive PreprocessingToken (header : Bool) : List Char → Prop
  | header_name w : header → HeaderName w → PreprocessingToken header w
  | identifier w : Identifier w → PreprocessingToken header w
  | pp_number w : PPNumber w → PreprocessingToken header w
  | character_constant w : CharacterConstant w → PreprocessingToken header w
  | string_literal w : StringLiteral w → PreprocessingToken header w
  | punctuator w : Punctuator w → PreprocessingToken header w
  /-- each non-white-space character that cannot be one of the above

  * **DD 6.4p1, 6.4p3** `Behavior.otherCategory`: "cannot be one of the above" reads as: `[c]` is
    of no other kind.
  * **UB 6.4p3** `Behavior.quoteOther`: `c` is `'` or `"`. **UB 5.1.1.2p1, phase 3; 4p2**
    `Behavior.partialToken`: an unterminated character constant or string literal ends up so.
  * **UB 5.2.1p3** `Behavior.nonBasicCharacter`: `c` is outside the basic source character set and
    phase 7 converts it to a token. -/
  | other c : ¬WhiteSpace c → ¬HeaderName [c] → ¬Identifier [c] → ¬PPNumber [c] →
      ¬CharacterConstant [c] → ¬StringLiteral [c] → ¬Punctuator [c] → PreprocessingToken header [c]
