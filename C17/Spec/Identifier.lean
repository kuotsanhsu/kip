module

public import C17.Spec.Characters
public import C17.Spec.Grammar

@[expose] public section

/-! # Universal character names (6.4.3) and identifiers (6.4.2.1)

Phase-7-reusable lexical grammar for UCNs and C identifiers. -/

inductive HexQuad : List Char → Prop
  | mk a b c d : HexadecimalDigit a → HexadecimalDigit b → HexadecimalDigit c →
      HexadecimalDigit d → HexQuad [a, b, c, d]

/-- **CV 6.4.3p2** `Behavior.ucnShortIdentifier`: which characters a universal character name may
name is a constraint, not syntax, so it is not checked here. -/
inductive UniversalCharacterName : List Char → Prop
  | u q : HexQuad q → UniversalCharacterName ('\\' :: 'u' :: q)
  | U q₁ q₂ : HexQuad q₁ → HexQuad q₂ → UniversalCharacterName ('\\' :: 'U' :: (q₁ ++ q₂))

def Nondigit (c : Char) : Prop := c = '_' ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')

/-- `identifier-nondigit` (**ID 6.4.2.1p1, 6.4.2.1p3** `Behavior.identifierCharacters`,
**UB 6.4.2.1p3** `Behavior.ucnInIdentifier`). -/
def IdentifierNondigit (w : List Char) : Prop := Single Nondigit w ∨ UniversalCharacterName w

inductive Identifier : List Char → Prop
  | nondigit n : IdentifierNondigit n → Identifier n
  | tail_nondigit s n : Identifier s → IdentifierNondigit n → Identifier (s ++ n)
  | tail_digit s d : Identifier s → Digit d → Identifier (s ++ [d])
