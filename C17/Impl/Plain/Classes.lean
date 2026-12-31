module

public import C17.Impl.Plain.Pred
public import C17.Decidable.Characters

/-! # Plain bytes and the characters they are (`decide +kernel`) -/

namespace Plain

/-- A byte is `*` or `/` exactly when its character is. -/
public
theorem beq_star_slash b : (Char.ofUInt8 b == '*') = (b == 0x2A) ∧ (Char.ofUInt8 b == '/') = (b == 0x2F) :=
  ⟨rfl, rfl⟩

public
theorem lt_of_plain : ∀ b, isPlain b → b < 0x80 := all _ (by decide +kernel)
public
theorem plain_ne : ∀ b, isPlain b → Char.ofUInt8 b ≠ '?' ∧ Char.ofUInt8 b ≠ '\\' := all _ (by decide +kernel)
public
theorem plain_of_space : ∀ b, isSpace b → isPlain b := all _ (by decide +kernel)
public
theorem space_iff : ∀ b, isPlain b → (isSpace b ↔ WhiteSpace (Char.ofUInt8 b)) := all _ (by decide +kernel)
public
theorem plain_of_ident : ∀ b, isIdent b → isPlain b := all _ (by decide +kernel)
public
theorem plain_of_number : ∀ b, isNumber b → isPlain b := all _ (by decide +kernel)
public
theorem lineChar : ∀ b, isLineChar b → isPlain b ∧ Char.ofUInt8 b ≠ '\n' := all _ (by decide +kernel)
public
theorem plain_of_schar : ∀ b, isSChar b → isPlain b := all _ (by decide +kernel)
public
theorem plain_of_cchar : ∀ b, isCChar b → isPlain b := all _ (by decide +kernel)

end Plain
