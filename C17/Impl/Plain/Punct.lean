module

public import C17.Impl.Plain.Pred
public import C17.Theory.PreprocessingToken

/-! # Punctuator, `.`, and `<` proofs for plain bytes (`decide +kernel`)

Checked in parallel with `C17.Impl.Plain.Classes`. -/

namespace Plain

public
theorem plain_of_punct : ∀ b, isPunct b → isPlain b := all _ (by decide +kernel)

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

/-- The second characters of punctuators. -/
def punctSeconds : List Char := ['>', '+', '-', '<', '=', '&', '|', '.', '#', ':', '%']

/-- A plain byte that continues no punctuator is no punctuator's second character. -/
public
theorem punct_not_cont (b : UInt8) (hb : isPlain b) (hc : !isPunctCont b) :
    ∀ p ∈ punctuators, p.toList[1]? ≠ some (Char.ofUInt8 b) := fun p hp e =>
  all (fun b => isPlain b → !isPunctCont b → Char.ofUInt8 b ∉ punctSeconds) (by decide +kernel) b
    hb hc ((by decide +kernel : ∀ w ∈ punctuatorWords, ∀ c ∈ w[1]?, c ∈ punctSeconds) _
      (Punctuator.toList_mem hp) _ e)

/-! ## Punctuators of two bytes -/

/-- `a b` is a punctuator that no punctuator continues, and `b` is plain. -/
public
abbrev Punct2Max (a b : UInt8) : Prop :=
  isPlain b ∧ Punctuator [Char.ofUInt8 a, Char.ofUInt8 b] ∧
    ∀ p ∈ punctuators, p.toList[0]? = some (Char.ofUInt8 a) →
      p.toList[1]? = some (Char.ofUInt8 b) → p.toList.length = 2

/-- `Punct2Max`, over `punctuatorWords`: what `decide` checks. -/
abbrev Punct2MaxWords (a b : UInt8) : Prop :=
  isPlain b ∧ [Char.ofUInt8 a, Char.ofUInt8 b] ∈ punctuatorWords ∧
    ∀ w ∈ punctuatorWords, w[0]? = some (Char.ofUInt8 a) → w[1]? = some (Char.ofUInt8 b) →
      w.length = 2

theorem Punct2MaxWords.spec {a b : UInt8} : Punct2MaxWords a b → Punct2Max a b
  | ⟨hb, hw, hl⟩ => ⟨hb, Punctuator.iff_mem.mpr hw, fun _ hp => hl _ (Punctuator.toList_mem hp)⟩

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
