module

public import C17.Theory.PreprocessingToken

@[expose] public section

/-! # Plain ASCII bytes for the Phase 3 fast path

Most bytes of a C source file are *plain*: ASCII, neither `?` (trigraph) nor `\` (line splice / UCN).
Keeping all 256-byte `decide +kernel` classification proofs in a leaf module depending only on
`C17.Theory.PreprocessingToken` allows Lake to build them in parallel with the lexer stack. -/

namespace Plain

@[inline] def isPlain (b : UInt8) : Bool := b < 0x80 && b != 0x3F && b != 0x5C
@[inline] def isSpace (b : UInt8) : Bool := b == 0x20 || b - 9 < 4
@[inline] def isNondigit (b : UInt8) : Bool := (b ||| 0x20) - 0x61 < 26 || b == 0x5F
@[inline] def isDigit (b : UInt8) : Bool := b - 0x30 < 10
@[inline] def isIdent (b : UInt8) : Bool := isNondigit b || isDigit b
@[inline] def isNumber (b : UInt8) : Bool := isIdent b || b == 0x2E
@[inline] def isQuote (b : UInt8) : Bool := b == 0x27 || b == 0x22
@[inline] def identStop (b : UInt8) : Bool := isPlain b && !isQuote b
@[inline] def numberStop (b : UInt8) : Bool := isPlain b && b != 0x2B && b != 0x2D

@[inline] def isPunct (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x2D | 0x2B | 0x26 | 0x2A | 0x7E | 0x21 | 0x25
  | 0x3E | 0x5E | 0x7C | 0x3A | 0x3B | 0x3D | 0x2C | 0x23 => true
  | _ => false

@[inline] def isSolo (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x7E | 0x2C | 0x3B => true
  | _ => false

@[inline] def isSChar (b : UInt8) : Bool := isPlain b && b != 0x22 && b != 0x0A
@[inline] def isCChar (b : UInt8) : Bool := isPlain b && b != 0x27 && b != 0x0A
@[inline] def isLineChar (b : UInt8) : Bool := isPlain b && b != 0x0A

@[inline] def isPunctCont (b : UInt8) : Bool :=
  match b with
  | 0x2D | 0x3E | 0x2B | 0x26 | 0x3D | 0x2A | 0x2F | 0x25 | 0x3C | 0x5E | 0x7C | 0x3A | 0x23 | 0x2E => true
  | _ => false

theorem all (P : UInt8 → Prop) [DecidablePred P] (h : ∀ n : Fin 256, P (UInt8.ofNat n)) (b : UInt8) : P b :=
  Eq.subst (motive := P) (UInt8.ofNat_toNat) (h ⟨b.toNat, b.toNat_lt⟩)

theorem plain_of_space : ∀ b, isSpace b → isPlain b := all _ (by decide +kernel)
theorem plain_of_ident : ∀ b, isIdent b → isPlain b := all _ (by decide +kernel)
theorem plain_of_number : ∀ b, isNumber b → isPlain b := all _ (by decide +kernel)
theorem plain_of_punct : ∀ b, isPunct b → isPlain b := all _ (by decide +kernel)
theorem ident_of_nondigit : ∀ b, isNondigit b → isIdent b ∧ isPlain b := all _ (by decide +kernel)
theorem number_of_digit : ∀ b, isDigit b → isPlain b := all _ (by decide +kernel)
theorem identStop_plain : ∀ b, identStop b → isPlain b := all _ (by decide +kernel)
theorem numberStop_plain : ∀ b, numberStop b → isPlain b := all _ (by decide +kernel)

theorem lt_of_plain : ∀ b, isPlain b → b < 0x80 := all _ (by decide +kernel)
theorem plain_ne : ∀ b, isPlain b → Char.ofUInt8 b ≠ '?' ∧ Char.ofUInt8 b ≠ '\\' := all _ (by decide +kernel)
theorem space_iff : ∀ b, isPlain b → (isSpace b ↔ WhiteSpace (Char.ofUInt8 b)) := all _ (by decide +kernel)
theorem ident : ∀ b, isIdent b → Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b) := all _ (by decide +kernel)

theorem not_ident : ∀ b, isPlain b → !isIdent b → !isQuote b →
    ¬Nondigit (Char.ofUInt8 b) ∧ ¬HexadecimalDigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '\\' ∧
      Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"' := all _ (by decide +kernel)

theorem number : ∀ b, isNumber b → Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b) ∨
    Char.ofUInt8 b = '.' := all _ (by decide +kernel)

theorem not_number : ∀ b, isPlain b → !isNumber b → b != 0x2B → b != 0x2D →
    ¬(Char.ofUInt8 b = '\\' ∨ Nondigit (Char.ofUInt8 b) ∨ HexadecimalDigit (Char.ofUInt8 b) ∨
      Char.ofUInt8 b = '.' ∨ Char.ofUInt8 b = '+' ∨ Char.ofUInt8 b = '-') := all _ (by decide +kernel)

theorem nondigit : ∀ b, isNondigit b →
    (Nondigit (Char.ofUInt8 b) ∧ ¬Digit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ∉ punctuatorHeads ∧
      Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '.') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') := all _ (by decide +kernel)

theorem digit : ∀ b, isDigit b →
    (Digit (Char.ofUInt8 b) ∧ ¬Nondigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ∉ punctuatorHeads ∧
      Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '\\' ∧
      Char.ofUInt8 b ≠ 'L' ∧ Char.ofUInt8 b ≠ 'u' ∧ Char.ofUInt8 b ≠ 'U') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') := all _ (by decide +kernel)

theorem punct : ∀ b, isPunct b →
    (Char.ofUInt8 b ∈ punctuatorHeads ∧ ¬Nondigit (Char.ofUInt8 b) ∧
      ¬HexadecimalDigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧
      Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '.' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ 'L' ∧
      Char.ofUInt8 b ≠ 'u' ∧ Char.ofUInt8 b ≠ 'U') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') := all _ (by decide +kernel)

theorem solo : ∀ b, isSolo b → isPunct b ∧ Char.ofUInt8 b ∈ "[](){}~,;".toList := all _ (by decide +kernel)

theorem schar : ∀ b, isSChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') := all _ (by decide +kernel)
theorem cchar : ∀ b, isCChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') := all _ (by decide +kernel)
theorem punct_not_cont : ∀ b, isPlain b → !isPunctCont b →
    ∀ p ∈ punctuators, p.toList[1]? ≠ some (Char.ofUInt8 b) := all _ (by decide +kernel)
theorem lineChar : ∀ b, isLineChar b → isPlain b ∧ Char.ofUInt8 b ≠ '\n' := all _ (by decide +kernel)


@[inline] def isPunct2Max (a b : UInt8) : Bool :=
  match a, b with
  | 0x2D, 0x3E | 0x2B, 0x2B | 0x2D, 0x2D | 0x3E, 0x3D | 0x3D, 0x3D | 0x21, 0x3D
  | 0x26, 0x26 | 0x7C, 0x7C | 0x2A, 0x3D | 0x25, 0x3D | 0x2B, 0x3D | 0x2D, 0x3D
  | 0x26, 0x3D | 0x5E, 0x3D | 0x7C, 0x3D | 0x23, 0x23 | 0x3A, 0x3E | 0x25, 0x3E => true
  | _, _ => false

theorem punct2Max_spec {a b : UInt8} (h : isPunct2Max a b) :
    isPlain b ∧ Punctuator [Char.ofUInt8 a, Char.ofUInt8 b] ∧
    ∀ p ∈ punctuators, p.toList[0]? = some (Char.ofUInt8 a) → p.toList[1]? = some (Char.ofUInt8 b) → p.toList.length = 2 := by
  unfold isPunct2Max at h; unfold Punctuator
  split at h
  all_goals first | decide +kernel | exact nomatch h

theorem dot_not_digit : ∀ b, isPlain b → !isDigit b → b != 0x2E → ¬Digit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '.' :=
  all _ (by decide +kernel)

theorem lt1_stop (b : UInt8) (h : isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25)
    (p : String) (hp : p ∈ punctuators) (h0 : p.toList[0]? = some '<') : p.toList[1]? ≠ some (Char.ofUInt8 b) := by
  have hc : ∀ p ∈ punctuators, p.toList[0]? = some '<' →
      p.toList[1]? = none ∨ p.toList[1]? = some '=' ∨ p.toList[1]? = some '<' ∨ p.toList[1]? = some ':' ∨ p.toList[1]? = some '%' := by
    decide +kernel
  have hne : Char.ofUInt8 b ≠ '=' ∧ Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ ':' ∧ Char.ofUInt8 b ≠ '%' :=
    all (fun b => (isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25) →
      Char.ofUInt8 b ≠ '=' ∧ Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ ':' ∧ Char.ofUInt8 b ≠ '%') (by decide +kernel) b h
  rcases hc p hp h0 with e | e | e | e | e <;> rw [e]
  · nofun
  · exact fun he => hne.1 (Option.some.inj he).symm
  · exact fun he => hne.2.1 (Option.some.inj he).symm
  · exact fun he => hne.2.2.1 (Option.some.inj he).symm
  · exact fun he => hne.2.2.2 (Option.some.inj he).symm

theorem lt_eq_max : Punctuator ['<', '='] ∧
    ∀ p ∈ punctuators, p.toList[0]? = some '<' → p.toList[1]? = some '=' → p.toList.length = 2 := by
  unfold Punctuator; decide +kernel

theorem lt_lt_stop (b : UInt8) (h : isPlain b && b != 0x3D)
    (p : String) (hp : p ∈ punctuators) (h0 : p.toList[0]? = some '<') (h1 : p.toList[1]? = some '<') :
    p.toList[2]? ≠ some (Char.ofUInt8 b) := by
  have hc : ∀ p ∈ punctuators, p.toList[0]? = some '<' → p.toList[1]? = some '<' →
      p.toList[2]? = none ∨ p.toList[2]? = some '=' := by decide +kernel
  have hne : Char.ofUInt8 b ≠ '=' := all (fun b => (isPlain b && b != 0x3D) → Char.ofUInt8 b ≠ '=') (by decide +kernel) b h
  rcases hc p hp h0 h1 with e | e <;> rw [e]
  · nofun
  · exact fun he => hne (Option.some.inj he).symm

theorem lt_lt_punct : Punctuator ['<', '<'] := by unfold Punctuator; decide

end Plain
