module

public import C17.Spec.Literal

/-! # Preprocessing tokens (6.4, A.1)

The lexical grammar of preprocessing tokens, over logical source lines: the characters after
translation phases 1 and 2 (5.1.1.2), with end-of-line indicators mapped to new-line characters,
trigraph sequences replaced, and lines spliced. This is the syntax only. Identifiers and universal
character names are in `C17.Spec.Identifier`, escape sequences and literals in `C17.Spec.Literal`,
since phase 7 reads them again. Where the standard leaves behavior open, the definition says so
with a tag from `Behavior` (**UB** undefined, **ID** implementation-defined, **LS**
locale-specific, **CV** constraint, **DD** deduced here):

* **ID 5.1.1.2p1, phase 1** `Behavior.sourceCharacters` and **LS 5.2.1p1**
  `Behavior.extendedCharacters`: every `Char` is a member of the source character set; those
  outside the basic character set are its extended characters. So a stray carriage return, which
  phase 1 should have mapped, is a preprocessing token of the last kind.
* **UB 5.1.1.2p1, phase 3** `Behavior.partialToken`, at `PreprocessingToken.other`.
* **DD 6.4p4** `Behavior.headerOverString` and `Behavior.longestOverHeader`, at
  `PreprocessingToken`: the choices among kinds that do not change which words are tokens. -/

/-! ## Preprocessing numbers (6.4.8) -/

/-- §6.4.4.2p1  *sign*: one of
```text
+ -
```
-/
@[expose]
public
def Sign (c : Char) : Prop := c = '+' ∨ c = '-'

/-- §6.4.8p1  *pp-number*:
```text
digit
. digit
pp-number digit
pp-number identifier-nondigit
pp-number e sign
pp-number E sign
pp-number p sign
pp-number P sign
pp-number .
```
-/
public
inductive PPNumber : List Char → Prop
  | digit d : Digit d → PPNumber [d]
  | dot_digit d : Digit d → PPNumber ['.', d]
  | tail_digit s d : PPNumber s → Digit d → PPNumber (s ++ [d])
  | tail_nondigit s n : PPNumber s → IdentifierNondigit n → PPNumber (s ++ n)
  /-- `pp-number e sign`, `pp-number E sign`, `pp-number p sign`, and `pp-number P sign` -/
  | tail_sign s e c : PPNumber s → (e = 'e' ∨ e = 'E' ∨ e = 'p' ∨ e = 'P') → Sign c →
      PPNumber (s ++ [e, c])
  | tail_dot s : PPNumber s → PPNumber (s ++ ['.'])

/-! ## Punctuators (6.4.6) -/

/-- §6.4.6p1  *punctuator*: one of
```text
[ ] ( ) { } . ->
++ -- & * + - ~ !
/ % << >> < > <= >= == != ^ | && ||
? : ; ...
= *= /= %= += -= <<= >>= &= ^= |=
, # ##
<: :> <% %> %: %:%:
```
-/
@[expose]
public
def punctuators : List String := [
  "[", "]", "(", ")", "{", "}", ".", "->",
  "++", "--", "&", "*", "+", "-", "~", "!",
  "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "^", "|", "&&", "||",
  "?", ":", ";", "...",
  "=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|=",
  ",", "#", "##",
  "<:", ":>", "<%", "%>", "%:", "%:%:"
]

/-- §6.4.6p1  *punctuator*: one of the `punctuators`. -/
@[expose]
public
def Punctuator (w : List Char) : Prop := w ∈ punctuators.map String.toList

/-! ## Header names (6.4.7) -/

/-- §6.4.7p1  *h-char*:
```text
any member of the source character set except
    the new-line character and >
```
-/
@[expose]
public
def HChar (c : Char) : Prop := c ≠ '\n' ∧ c ≠ '>'

/-- §6.4.7p1  *q-char*:
```text
any member of the source character set except
    the new-line character and "
```
-/
@[expose]
public
def QChar (c : Char) : Prop := c ≠ '\n' ∧ c ≠ '"'

/-- §6.4.7p1  *header-name*:
```text
< h-char-sequence >
" q-char-sequence "
```
An *h-char-sequence* is `Plus (Single HChar)`, a *q-char-sequence* `Plus (Single QChar)`.

* **UB 6.4.7p3** `Behavior.headerNameCharacters`: `'`, `\`, `"`, `//` or `/*` within the angle
  brackets, or `'`, `\`, `//` or `/*` within the quotes.
* **DD 6.4.9p1, 6.4.7p3** `Behavior.commentInHeaderName`: `//` and `/*` within are part of the
  header name, not comments.
-/
public
inductive HeaderName : List Char → Prop
  | angle s : Plus (Single HChar) s → HeaderName ('<' :: (s ++ ['>']))
  | quote s : Plus (Single QChar) s → HeaderName ('"' :: (s ++ ['"']))

/-! ## Preprocessing tokens (6.4) -/

/-- §6.4p1  *preprocessing-token*:
```text
header-name
identifier
pp-number
character-constant
string-literal
punctuator
each non-white-space character that cannot be one of the above
```
Header names are recognized only if `header`.

* **ID 6.4p4, 6.4.7p3** `Behavior.headerContext`: header names are recognized within `#include`
  directives, and in implementation-defined places within `#pragma` directives; whoever lexes
  says which, as `header`.
* **DD 6.4p4** `Behavior.headerOverString`: a word that is both a header name and a string literal
  is a header name; both constructors apply, and whoever reads the kind takes `header_name`.
* **DD 6.4p4** `Behavior.longestOverHeader`: the longest token comes first, so a header name never
  wins over a longer string literal.
-/
public
inductive PreprocessingToken (header : Bool) : List Char → Prop
  | header_name        w : HeaderName        w → header → PreprocessingToken header w
  | identifier         w : Identifier        w → PreprocessingToken header w
  | pp_number          w : PPNumber          w → PreprocessingToken header w
  | character_constant w : CharacterConstant w → PreprocessingToken header w
  | string_literal     w : StringLiteral     w → PreprocessingToken header w
  | punctuator         w : Punctuator        w → PreprocessingToken header w
  /-- each non-white-space character that cannot be one of the above

  * **DD 6.4p1, 6.4p3** `Behavior.otherCategory`: "cannot be one of the above" reads as: `[c]` is
    of no other kind.
  * **UB 6.4p3** `Behavior.quoteOther`: `c` is `'` or `"`. **UB 5.1.1.2p1, phase 3; 4p2**
    `Behavior.partialToken`: an unterminated character constant or string literal ends up so.
  * **UB 5.2.1p3** `Behavior.nonBasicCharacter`: `c` is outside the basic source character set and
    phase 7 converts it to a token. -/
  | other c :
      ¬WhiteSpace                c
    ∧ ¬HeaderName               [c]
    ∧ ¬Identifier               [c]
    ∧ ¬PPNumber                 [c]
    ∧ ¬CharacterConstant        [c]
    ∧ ¬StringLiteral            [c]
    ∧ ¬Punctuator               [c]
    → PreprocessingToken header [c]
