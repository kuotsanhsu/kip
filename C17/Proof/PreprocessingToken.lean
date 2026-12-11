module

public import C17.Impl.PreprocessingTokenLexer

@[expose] public section

/-! # Lexing preprocessing tokens never gets stuck -/

open FiniteStream Lexer

namespace PreprocessingToken

variable {ρ : Type} [FiniteStream ρ Char]

/-- Every non-white-space character is a preprocessing token on its own or starts a longer one. -/
theorem single {header c} (hc : ¬WhiteSpace c) : PreprocessingToken header [c] :=
  if h₁ : Nondigit c then .identifier _ (identifier_single.mpr h₁)
  else if h₂ : Digit c then .pp_number _ (ppNumber_single.mpr h₂)
  else if h₃ : c ∈ singlePunctuators then .punctuator _ (punctuator_single.mpr h₃)
  else match other_iff.mp ⟨hc, h₁, h₂, h₃⟩ with
    | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- Lexing never gets stuck: at a character that is not white space there is a next token. -/
theorem lexeme?_isSome (header) (origin : ρ) {c w} (h : toList origin = c :: w)
    (hc : ¬WhiteSpace c) : (lexeme? header origin).isSome :=
  match (lex header).lexeme?_longest origin (k := 1)
    (Eq.subst (motive := fun l => 1 ≤ l.length) h.symm (Nat.succ_le_succ (Nat.zero_le _)))
    (Eq.subst (motive := fun l => PreprocessingToken header (l.take 1)) h.symm (single hc)) with
  | ⟨_, ht, _⟩ => Option.isSome_iff_exists.mpr
      ⟨_, Eq.subst (motive := (· = some _)) (lexeme?_eq header origin).symm ht⟩

end PreprocessingToken
