module

public import C17.Impl.PreprocessingTokenLexer
import C17.Theory.PreprocessingToken

/-! # Lexing preprocessing tokens never gets stuck -/

namespace FiniteStream.Lexer.preprocessingToken

variable {ρ : Type} [FiniteStream ρ Char]

/-- Lexing never gets stuck: at a character that is not white space there is a next token. -/
public
theorem lexeme?_isSome (header) (origin : ρ) {c w} (h : toList origin = c :: w)
    (hc : ¬WhiteSpace c) : (lexeme? header origin).isSome :=
  let ⟨t, ht, _⟩ := (preprocessingToken header).lexeme?_longest (origin := origin) (k := 1)
    (h ▸ w.length.succ_pos) (h ▸ PreprocessingToken.single hc)
  Option.isSome_iff_exists.mpr ⟨t, (lexeme?_eq header origin).trans ht⟩

end FiniteStream.Lexer.preprocessingToken
