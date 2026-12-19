module

public import C17.Theory.PreprocessingToken

/-! # Plain bytes, for the fast path

Most bytes of a C source file are *plain*: ASCII, but neither `?`, which may start a trigraph
sequence, nor `\`, which may start a line splice or a universal character name. Here are the
classes of plain bytes that the fast path reads, with their facts, each checked for all 256 bytes
by `decide +kernel`. This module needs only the theory of preprocessing tokens, so Lake builds these
proofs alongside the lexers. -/

namespace Plain

/-- ASCII, not `?`, not `\`. -/
@[inline]
public
def isPlain (b : UInt8) : Bool := b < 0x80 && b != 0x3F && b != 0x5C
/-- Space, horizontal tab, new-line, vertical tab, form feed. -/
@[inline]
public
def isSpace (b : UInt8) : Bool := b == 0x20 || b - 9 < 4
/-- A letter or `_`. -/
@[inline]
public
def isNondigit (b : UInt8) : Bool := (b ||| 0x20) - 0x61 < 26 || b == 0x5F
/-- A decimal digit. -/
@[inline]
public
def isDigit (b : UInt8) : Bool := b - 0x30 < 10
/-- What continues an identifier of plain bytes. -/
@[inline]
public
def isIdent (b : UInt8) : Bool := isNondigit b || isDigit b
/-- What continues a preprocessing number of plain bytes, but for a sign. -/
@[inline]
public
def isNumber (b : UInt8) : Bool := isIdent b || b == 0x2E
/-- A quote. -/
@[inline]
public
def isQuote (b : UInt8) : Bool := b == 0x27 || b == 0x22
/-- Where an identifier may stop: at a plain byte, but not a quote. -/
@[inline]
public
def identStop (b : UInt8) : Bool := isPlain b && !isQuote b
/-- Where a preprocessing number may stop: at a plain byte, but not a sign. -/
@[inline]
public
def numberStop (b : UInt8) : Bool := isPlain b && b != 0x2B && b != 0x2D

/-- A punctuator's first byte, from which only punctuators start: not `.` (which may start a
number), not `<` (which may start a header name), not `/` (which may start a comment), not `?`. -/
@[inline]
public
def isPunct (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x2D | 0x2B | 0x26 | 0x2A | 0x7E | 0x21 | 0x25
  | 0x3E | 0x5E | 0x7C | 0x3A | 0x3B | 0x3D | 0x2C | 0x23 => true
  | _ => false

/-- A punctuator that no punctuator continues: `[ ] ( ) { } ~ , ;`. -/
@[inline]
public
def isSolo (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x7E | 0x2C | 0x3B => true
  | _ => false

/-- A character of a string literal that needs no escape, and is plain: not `"`, not new-line. -/
@[inline]
public
def isSChar (b : UInt8) : Bool := isPlain b && b != 0x22 && b != 0x0A
/-- A character of a character constant that needs no escape, and is plain: not `'`, not
new-line. -/
@[inline]
public
def isCChar (b : UInt8) : Bool := isPlain b && b != 0x27 && b != 0x0A
/-- A character of a line comment, and plain: not new-line. -/
@[inline]
public
def isLineChar (b : UInt8) : Bool := isPlain b && b != 0x0A

/-- What may continue a punctuator: each second character of one, and a few more. -/
@[inline]
public
def isPunctCont (b : UInt8) : Bool :=
  match b with
  | 0x2D | 0x3E | 0x2B | 0x26 | 0x3D | 0x2A | 0x2F | 0x25 | 0x3C | 0x5E | 0x7C | 0x3A | 0x23
  | 0x2E => true
  | _ => false

/-- Facts of each byte, checked for all 256. -/
public
theorem all (P : UInt8 → Prop) [DecidablePred P] (h : ∀ n : Fin 256, P (UInt8.ofNat n))
    (b : UInt8) : P b :=
  Eq.subst (motive := P) (UInt8.ofNat_toNat) (h ⟨b.toNat, b.toNat_lt⟩)

/-- A byte known by its value is plain, if the value is. -/
public
theorem plain_of_eq {b b' : UInt8} (h : b = b') (hb : isPlain b' := by decide) : isPlain b :=
  (congrArg isPlain h).trans hb
/-- The character of a byte known by its value. -/
public
theorem char_of_eq {b b' : UInt8} {x : Char} (h : b = b') (hx : Char.ofUInt8 b' = x := by decide) :
    Char.ofUInt8 b = x :=
  (congrArg Char.ofUInt8 h).trans hx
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
theorem plain_of_punct : ∀ b, isPunct b → isPlain b := all _ (by decide +kernel)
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

/-- What starts a punctuator here starts no other kind of preprocessing token (`punctuator_of`),
nor a comment or quote. -/
public
theorem punct : ∀ b, isPunct b →
    (Char.ofUInt8 b ∈ punctuatorHeads ∧ ¬Nondigit (Char.ofUInt8 b) ∧
      ¬HexadecimalDigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧
      Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '.' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ 'L' ∧
      Char.ofUInt8 b ≠ 'u' ∧ Char.ofUInt8 b ≠ 'U') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') :=
  all _ (by decide +kernel)

public
theorem solo : ∀ b, isSolo b → isPunct b ∧ Char.ofUInt8 b ∈ soloPunctuators :=
  all _ (by decide +kernel)

public
theorem schar : ∀ b, isSChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') :=
  all _ (by decide +kernel)
public
theorem cchar : ∀ b, isCChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') :=
  all _ (by decide +kernel)
/-- The second characters of punctuators. -/
def punctSeconds : List Char := ['>', '+', '-', '<', '=', '&', '|', '.', '#', ':', '%']

/-- A plain byte that continues no punctuator is no punctuator's second character. -/
public
theorem punct_not_cont (b : UInt8) (hb : isPlain b) (hc : !isPunctCont b) :
    ∀ p ∈ punctuators, p.toList[1]? ≠ some (Char.ofUInt8 b) := fun p hp e =>
  all (fun b => isPlain b → !isPunctCont b → Char.ofUInt8 b ∉ punctSeconds) (by decide +kernel) b
    hb hc ((by decide +kernel : ∀ w ∈ punctuatorWords, ∀ c ∈ w[1]?, c ∈ punctSeconds) _
      (Punctuator.toList_mem hp) _ e)
public
theorem lineChar : ∀ b, isLineChar b → isPlain b ∧ Char.ofUInt8 b ≠ '\n' :=
  all _ (by decide +kernel)

/-! ## Punctuators of two bytes -/

/-- `a b` is a punctuator that no punctuator continues, and `b` is plain. -/
public
abbrev Punct2Max (a b : UInt8) : Prop :=
  isPlain b ∧ Punctuator [Char.ofUInt8 a, Char.ofUInt8 b] ∧
    ∀ p ∈ punctuators, p.toList[0]? = some (Char.ofUInt8 a) →
      p.toList[1]? = some (Char.ofUInt8 b) → p.toList.length = 2

/-- `Punct2Max`, over `punctuatorWords`: what `decide` checks. -/
public
abbrev Punct2MaxWords (a b : UInt8) : Prop :=
  isPlain b ∧ [Char.ofUInt8 a, Char.ofUInt8 b] ∈ punctuatorWords ∧
    ∀ w ∈ punctuatorWords, w[0]? = some (Char.ofUInt8 a) → w[1]? = some (Char.ofUInt8 b) →
      w.length = 2

public
theorem Punct2MaxWords.spec {a b : UInt8} : Punct2MaxWords a b → Punct2Max a b
  | ⟨hb, hw, hl⟩ => ⟨hb, Punctuator.iff_mem.mpr hw, fun _ hp => hl _ (Punctuator.toList_mem hp)⟩

/-- The bytes `a` of the punctuators `a=` that no punctuator continues. -/
@[inline]
def isEqMax (a : UInt8) : Bool :=
  a == 0x3E || a == 0x3D || a == 0x21 || a == 0x2A || a == 0x25 || a == 0x2B || a == 0x2D ||
    a == 0x26 || a == 0x5E || a == 0x7C
/-- The bytes `a` of the punctuators `a>` that no punctuator continues. -/
@[inline]
def isGtMax (a : UInt8) : Bool := a == 0x2D || a == 0x3A || a == 0x25
/-- The bytes `a` of the punctuators `aa` that no punctuator continues. -/
@[inline]
def isTwiceMax (a : UInt8) : Bool :=
  a == 0x2B || a == 0x2D || a == 0x26 || a == 0x7C || a == 0x23

/-- The punctuators `a b` of two characters that no punctuator continues. -/
@[inline]
public
def isPunct2Max (a b : UInt8) : Bool :=
  (b == 0x3D && isEqMax a) || (b == 0x3E && isGtMax a) || (a == b && isTwiceMax a)

public
theorem punct2Max_spec {a b : UInt8} (h : isPunct2Max a b) : Punct2Max a b :=
  match (Bool.or_eq_true ..).mp h with
  | .inl h => match (Bool.or_eq_true ..).mp h with
    | .inl h => match (Bool.and_eq_true ..).mp h with
      | ⟨hb, ha⟩ => Eq.subst (motive := Punct2Max a) (eq_of_beq hb).symm
          (all (fun a => isEqMax a → Punct2MaxWords a 0x3D) (by decide +kernel) a ha).spec
    | .inr h => match (Bool.and_eq_true ..).mp h with
      | ⟨hb, ha⟩ => Eq.subst (motive := Punct2Max a) (eq_of_beq hb).symm
          (all (fun a => isGtMax a → Punct2MaxWords a 0x3E) (by decide +kernel) a ha).spec
  | .inr h => match (Bool.and_eq_true ..).mp h with
    | ⟨hab, ha⟩ => Eq.subst (motive := Punct2Max a) (eq_of_beq hab)
        (all (fun a => isTwiceMax a → Punct2MaxWords a a) (by decide +kernel) a ha).spec

/-- After `.`, a plain byte that is no digit and no `.` ends the token. -/
public
theorem dot_not_digit : ∀ b, isPlain b → !isDigit b → b != 0x2E →
    ¬Digit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '.' :=
  all _ (by decide +kernel)

/-! ## Punctuators that start with `<`

`<` may also start a header name, so the fast path reads it apart from `isPunct`. -/

/-- After `<`, a plain byte other than `=`, `<`, `:` and `%` continues no punctuator. -/
public
theorem lt1_stop (b : UInt8) (h : isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25)
    (p : String) (hp : p ∈ punctuators) (h0 : p.toList[0]? = some '<') :
    p.toList[1]? ≠ some (Char.ofUInt8 b) := fun he =>
  all (fun b => (isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25) →
      some (Char.ofUInt8 b) ∉ [none, some '=', some '<', some ':', some '%'])
    (by decide +kernel) b h
    (Eq.subst (motive := (· ∈ _)) he ((by decide +kernel : ∀ w ∈ punctuatorWords,
      w[0]? = some '<' → w[1]? ∈ [none, some '=', some '<', some ':', some '%'])
      _ (Punctuator.toList_mem hp) h0))

/-- `<=` is a punctuator that no punctuator continues. -/
public
theorem lt_eq_max : Punctuator ['<', '='] ∧
    ∀ p ∈ punctuators, p.toList[0]? = some '<' → p.toList[1]? = some '=' → p.toList.length = 2 :=
  ⟨Punctuator.iff_mem.mpr (by decide +kernel), fun _ hp =>
    (by decide +kernel : ∀ w ∈ punctuatorWords, w[0]? = some '<' → w[1]? = some '=' → w.length = 2)
      _ (Punctuator.toList_mem hp)⟩

/-- After `<<`, a plain byte other than `=` continues no punctuator. -/
public
theorem lt_lt_stop (b : UInt8) (h : isPlain b && b != 0x3D)
    (p : String) (hp : p ∈ punctuators) (h0 : p.toList[0]? = some '<')
    (h1 : p.toList[1]? = some '<') :
    p.toList[2]? ≠ some (Char.ofUInt8 b) := fun he =>
  all (fun b => (isPlain b && b != 0x3D) → some (Char.ofUInt8 b) ∉ [none, some '='])
    (by decide +kernel) b h
    (Eq.subst (motive := (· ∈ _)) he ((by decide +kernel : ∀ w ∈ punctuatorWords,
      w[0]? = some '<' → w[1]? = some '<' → w[2]? ∈ [none, some '='])
      _ (Punctuator.toList_mem hp) h0 h1))

public
theorem lt_lt_punct : Punctuator ['<', '<'] := Punctuator.iff_mem.mpr (by decide +kernel)

end Plain
