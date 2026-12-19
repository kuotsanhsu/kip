module

public import C17.Spec.Characters
public import C17.Spec.Grammar

/-! # Universal character names (6.4.3) and identifiers (6.4.2.1)

The words of identifiers, and of the universal character names that identifiers, character
constants and string literals may hold. Phase 7 reads the same words when it converts
preprocessing tokens to tokens, so they stand on their own, apart from `PreprocessingToken`. -/

/-! ## Universal character names (6.4.3) -/

/-- §6.4.3p1  *hex-quad*:
```text
hexadecimal-digit hexadecimal-digit hexadecimal-digit hexadecimal-digit
```
-/
public
inductive HexQuad : List Char → Prop
  | mk a b c d : HexadecimalDigit a → HexadecimalDigit b → HexadecimalDigit c →
      HexadecimalDigit d → HexQuad [a, b, c, d]

/-- §6.4.3p1  *universal-character-name*:
```text
\u hex-quad
\U hex-quad hex-quad
```

**CV 6.4.3p2** `Behavior.ucnShortIdentifier`: which characters a universal character name may
name is a constraint, not syntax, so it is not checked here.
-/
public
inductive UniversalCharacterName : List Char → Prop
  | u q : HexQuad q → UniversalCharacterName ('\\' :: 'u' :: q)
  | U q₁ q₂ : HexQuad q₁ → HexQuad q₂ → UniversalCharacterName ('\\' :: 'U' :: (q₁ ++ q₂))

/-! ## Identifiers (6.4.2.1) -/

/-- §6.4.2.1p1  *nondigit*: one of
```text
_ a b c d e f g h i j k l m
  n o p q r s t u v w x y z
  A B C D E F G H I J K L M
  N O P Q R S T U V W X Y Z
```
-/
@[expose]
public
def Nondigit (c : Char) : Prop := c = '_' ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')

/-- §6.4.2.1p1  *identifier-nondigit*:
```text
nondigit
universal-character-name
other implementation-defined characters
```

* **ID 6.4.2.1p1, 6.4.2.1p3** `Behavior.identifierCharacters`: there are no other
  implementation-defined characters: `$` and extended characters are tokens of the last kind, as
  in the example of 6.4.7p4.
* **UB 6.4.2.1p3** `Behavior.ucnInIdentifier`: universal character names outside Annex D.1, or
  from D.2 first, are syntax here; their behavior is undefined.
-/
@[expose]
public
def IdentifierNondigit (w : List Char) : Prop := Single Nondigit w ∨ UniversalCharacterName w

/-- §6.4.2.1p1  *identifier*:
```text
identifier-nondigit
identifier identifier-nondigit
identifier digit
```
-/
public
inductive Identifier : List Char → Prop
  | nondigit n : IdentifierNondigit n → Identifier n
  | tail_nondigit s n : Identifier s → IdentifierNondigit n → Identifier (s ++ n)
  | tail_digit s d : Identifier s → Digit d → Identifier (s ++ [d])
