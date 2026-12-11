module

public import C17.Spec.Literal

@[expose] public section

/-! # Preprocessing tokens (6.4, A.1)

The lexical grammar of preprocessing tokens, over logical source lines (after phases 1 and 2).
Phase-7-reusable leaves live in `C17.Spec.Identifier`, `C17.Spec.Literal`, and
`C17.Spec.IntegerConstant`. -/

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

/-- `< h-char-sequence >` and `" q-char-sequence "` (**UB 6.4.7p3** `Behavior.headerNameCharacters`,
**DD 6.4.9p1, 6.4.7p3** `Behavior.commentInHeaderName`). -/
inductive HeaderName : List Char → Prop
  | angle s : Plus (Single HChar) s → HeaderName ('<' :: (s ++ ['>']))
  | quote s : Plus (Single QChar) s → HeaderName ('"' :: (s ++ ['"']))

/-! ## Preprocessing tokens (6.4) -/

/-- `preprocessing-token`, where header names are recognized only if `header`
(**ID 6.4p4, 6.4.7p3** `Behavior.headerContext`, **DD 6.4p4** `Behavior.headerOverString`,
`Behavior.longestOverHeader`). -/
inductive PreprocessingToken (header : Bool) : List Char → Prop
  | header_name w : header → HeaderName w → PreprocessingToken header w
  | identifier w : Identifier w → PreprocessingToken header w
  | pp_number w : PPNumber w → PreprocessingToken header w
  | character_constant w : CharacterConstant w → PreprocessingToken header w
  | string_literal w : StringLiteral w → PreprocessingToken header w
  | punctuator w : Punctuator w → PreprocessingToken header w
  /-- each non-white-space character that cannot be one of the above (**DD 6.4p1, 6.4p3**
  `Behavior.otherCategory`, **UB 6.4p3** `Behavior.quoteOther`, **UB 5.1.1.2p1, phase 3; 4p2**
  `Behavior.partialToken`, **UB 5.2.1p3** `Behavior.nonBasicCharacter`). -/
  | other c : ¬WhiteSpace c → ¬HeaderName [c] → ¬Identifier [c] → ¬PPNumber [c] →
      ¬CharacterConstant [c] → ¬StringLiteral [c] → ¬Punctuator [c] → PreprocessingToken header [c]
