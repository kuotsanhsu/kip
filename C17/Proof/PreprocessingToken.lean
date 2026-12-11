module

public import C17.Impl.PreprocessingTokenLexer

@[expose] public section

/-! # Lexing preprocessing tokens never gets stuck -/

/-- Every non-white-space character is a preprocessing token on its own or starts a longer one. -/
theorem PreprocessingToken.single {header c} (hc : ¬WhiteSpace c) :
    PreprocessingToken header [c] :=
  if h₁ : Nondigit c then .identifier _ (Identifier.singleton_iff.mpr h₁)
  else if h₂ : Digit c then .pp_number _ (PPNumber.singleton_iff.mpr h₂)
  else if h₃ : c ∈ singlePunctuators then .punctuator _ (Punctuator.singleton_iff.mpr h₃)
  else match OtherChar.iff.mp ⟨hc, h₁, h₂, h₃⟩ with
    | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇

namespace FiniteStream.Lexer.preprocessingToken

variable {ρ : Type} [FiniteStream ρ Char]

/-- Lexing never gets stuck: at a character that is not white space there is a next token. -/
theorem lexeme?_isSome (header) (origin : ρ) {c w} (h : toList origin = c :: w)
    (hc : ¬WhiteSpace c) : (lexeme? header origin).isSome :=
  match (preprocessingToken header).lexeme?_longest origin (k := 1)
    (Eq.subst (motive := fun l => 1 ≤ l.length) h.symm (Nat.succ_le_succ (Nat.zero_le _)))
    (Eq.subst (motive := fun l => PreprocessingToken header (l.take 1)) h.symm
      (PreprocessingToken.single hc)) with
  | ⟨_, ht, _⟩ => Option.isSome_iff_exists.mpr
      ⟨_, Eq.subst (motive := (· = some _)) (lexeme?_eq header origin).symm ht⟩

end FiniteStream.Lexer.preprocessingToken
