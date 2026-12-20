module

public import C17.Impl.Plain.Pred
public import C17.Theory.PreprocessingToken

/-! # Character-class proofs for plain bytes (`decide +kernel`)

Checked in parallel with `C17.Impl.Plain.Punct`. -/

namespace Plain

/-- A byte is `*` or `/` exactly when its character is. -/
public
theorem beq_star_slash : ∀ b, (Char.ofUInt8 b == '*') = (b == 0x2A) ∧
    (Char.ofUInt8 b == '/') = (b == 0x2F) :=
  all _ (by decide +kernel)

public
theorem plain_of_space : ∀ b, isSpace b → isPlain b := all _ (by decide +kernel)
public
theorem plain_of_ident : ∀ b, isIdent b → isPlain b := all _ (by decide +kernel)
public
theorem plain_of_number : ∀ b, isNumber b → isPlain b := all _ (by decide +kernel)
public
theorem ident_of_nondigit : ∀ b, isNondigit b → isIdent b ∧ isPlain b := all _ (by decide +kernel)
public
theorem number_of_digit : ∀ b, isDigit b → isPlain b := all _ (by decide +kernel)
public
theorem identStop_plain : ∀ b, identStop b → isPlain b := all _ (by decide +kernel)
public
theorem numberStop_plain : ∀ b, numberStop b → isPlain b := all _ (by decide +kernel)

public
theorem lt_of_plain : ∀ b, isPlain b → b < 0x80 := all _ (by decide +kernel)
public
theorem plain_ne : ∀ b, isPlain b → Char.ofUInt8 b ≠ '?' ∧ Char.ofUInt8 b ≠ '\\' :=
  all _ (by decide +kernel)
public
theorem space_iff : ∀ b, isPlain b → (isSpace b ↔ WhiteSpace (Char.ofUInt8 b)) :=
  all _ (by decide +kernel)

/-- Each byte that continues an identifier is a letter, `_` or digit. -/
public
theorem ident : ∀ b, isIdent b → Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b) :=
  all _ (by decide +kernel)

/-- A plain byte that continues no identifier, and is no quote, is no character that could. -/
public
theorem not_ident : ∀ b, isPlain b → !isIdent b → !isQuote b →
    ¬Nondigit (Char.ofUInt8 b) ∧ ¬HexadecimalDigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '\\' ∧
      Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"' := all _ (by decide +kernel)

/-- Each byte that continues a number is a letter, `_`, digit or `.`. -/
public
theorem number : ∀ b, isNumber b → Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b) ∨
    Char.ofUInt8 b = '.' := all _ (by decide +kernel)

/-- A plain byte that continues no number, and is no sign, is no character that could. -/
public
theorem not_number : ∀ b, isPlain b → !isNumber b → b != 0x2B → b != 0x2D →
    ¬(Char.ofUInt8 b = '\\' ∨ Nondigit (Char.ofUInt8 b) ∨ HexadecimalDigit (Char.ofUInt8 b) ∨
      Char.ofUInt8 b = '.' ∨ Char.ofUInt8 b = '+' ∨ Char.ofUInt8 b = '-') :=
  all _ (by decide +kernel)

/-- What starts an identifier starts no other kind of preprocessing token (what
`identifier_stop` needs), nor a comment or quote (what `element?_of_ppToken` needs). -/
public
theorem nondigit : ∀ b, isNondigit b →
    (Nondigit (Char.ofUInt8 b) ∧ ¬Digit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ∉ punctuatorHeads ∧
      Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '.') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') :=
  all _ (by decide +kernel)

/-- What starts a number starts no other kind of preprocessing token (`number_stop`), nor a comment
or quote. -/
public
theorem digit : ∀ b, isDigit b →
    (Digit (Char.ofUInt8 b) ∧ ¬Nondigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ∉ punctuatorHeads ∧
      Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '\\' ∧
      Char.ofUInt8 b ≠ 'L' ∧ Char.ofUInt8 b ≠ 'u' ∧ Char.ofUInt8 b ≠ 'U') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') :=
  all _ (by decide +kernel)

public
theorem schar : ∀ b, isSChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') :=
  all _ (by decide +kernel)

public
theorem cchar : ∀ b, isCChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') :=
  all _ (by decide +kernel)

public
theorem lineChar : ∀ b, isLineChar b → isPlain b ∧ Char.ofUInt8 b ≠ '\n' :=
  all _ (by decide +kernel)

end Plain
