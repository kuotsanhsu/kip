module

public import C17.Impl.Plain.Pred
public import C17.Impl.TokenAutomaton
import C17.Theory.PreprocessingToken

/-! # What the automaton of preprocessing tokens does at plain bytes (`decide +kernel`) -/

open Token (State step)

deriving instance DecidableEq for State, Step

namespace Plain

/-- A plain byte that starts a preprocessing token but no comment, literal or header name. -/
public
abbrev Starts (b : UInt8) : Prop := isPlain b ∧
  (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') ∧ Char.ofUInt8 b ≠ '<'
public
theorem Starts.not_header {b w} (h : Starts b) : ¬HeaderName (Char.ofUInt8 b :: w) :=
  HeaderName.not_start h.right.right h.right.left.right.right

/-! ## Identifiers and preprocessing numbers -/

/-- The states that have read an identifier. -/
public
def ids : List State := [.id, .u, .u8, .ul]
public
theorem ids_accept : ∀ q ∈ ids, Token.accept q := by decide
public
theorem nondigit : ∀ b, isNondigit b → Starts b ∧ ∃ q ∈ ids, step .start (Char.ofUInt8 b) = .to q :=
  all _ (by decide +kernel)
public
theorem ident : ∀ b, isIdent b → ∀ q ∈ ids, ∃ r ∈ ids, step q (Char.ofUInt8 b) = .to r :=
  all _ (by decide +kernel)
public
theorem ident_stop : ∀ b, identStop b → isIdent b = false →
    isPlain b ∧ ∀ q ∈ ids, step q (Char.ofUInt8 b) = .stop :=
  all _ (by decide +kernel)

/-- The states that have read a preprocessing number. -/
public
def nums : List State := [.num, .numE]
public
theorem nums_accept : ∀ q ∈ nums, Token.accept q := by decide
public
theorem digit : ∀ b, isDigit b → Starts b ∧ ∃ q ∈ nums, step .start (Char.ofUInt8 b) = .to q :=
  all _ (by decide +kernel)
public
theorem number : ∀ b, isNumber b → ∀ q ∈ nums, ∃ r ∈ nums, step q (Char.ofUInt8 b) = .to r :=
  all _ (by decide +kernel)
public
theorem number_stop : ∀ b, numberStop b → isNumber b = false →
    isPlain b ∧ ∀ q ∈ nums, step q (Char.ofUInt8 b) = .stop :=
  all _ (by decide +kernel)

/-! ## Literals -/

public
theorem str : ∀ b, isSChar b → ∀ q ∈ [State.str], ∃ r ∈ [State.str], step q (Char.ofUInt8 b) = .to r :=
  all _ (by decide +kernel)
public
theorem ch0 : ∀ b, isCChar b → step .ch0 (Char.ofUInt8 b) = .to .ch := all _ (by decide +kernel)
public
theorem ch : ∀ b, isCChar b → ∀ q ∈ [State.ch], ∃ r ∈ [State.ch], step q (Char.ofUInt8 b) = .to r :=
  all _ (by decide +kernel)

/-! ## Punctuators -/

/-- The states after the first byte of a punctuator. -/
public
def puncts : List State := [.done, .eqOnly, .minus, .plus, .amp, .pipe, .pct, .gt, .hash, .colon]
public
theorem puncts_accept : ∀ q ∈ puncts, Token.accept q := by decide
public
theorem punct : ∀ b, isPunct b → Starts b ∧ ∃ q ∈ puncts, step .start (Char.ofUInt8 b) = .to q :=
  all _ (by decide +kernel)
public
theorem punct_stop : ∀ b, isPlain b && !isPunctCont b →
    isPlain b ∧ ∀ q ∈ puncts, step q (Char.ofUInt8 b) = .stop :=
  all _ (by decide +kernel)
public
theorem solo : ∀ b, isSolo b → Starts b ∧ step .start (Char.ofUInt8 b) = .to .done := all _ (by decide +kernel)

/-- `a b` is a punctuator that nothing continues, and `b` is plain. -/
public
abbrev Punct2 (a b : UInt8) : Prop :=
  isPlain b ∧ Token.automaton.next (step .start (Char.ofUInt8 a)) (Char.ofUInt8 b) = .to .done

public
theorem punct2 {a b : UInt8} (h : isPunct2Max a b) : Punct2 a b :=
  have eq : ∀ a, isEqMax a → Punct2 a 0x3D := all _ (by decide +kernel)
  have gt : ∀ a, isGtMax a → Punct2 a 0x3E := all _ (by decide +kernel)
  have twice : ∀ a, isTwiceMax a → Punct2 a a := all _ (by decide +kernel)
  by grind [isPunct2Max]

public
theorem dot : ∀ b, b = 0x2E → Starts b ∧ step .start (Char.ofUInt8 b) = .to .dot
  | _, rfl => by decide
/-- After `.`: neither a digit nor another `.`. -/
public
theorem dot_stop : ∀ b, isPlain b && !isDigit b && b != 0x2E → isPlain b ∧ step .dot (Char.ofUInt8 b) = .stop :=
  all _ (by decide +kernel)
public
theorem lt : ∀ b, b = 0x3C → isPlain b ∧ (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') ∧
    step .start (Char.ofUInt8 b) = .to .lt
  | _, rfl => by decide
public
theorem ltEq : ∀ b, b = 0x3D → isPlain b ∧ step .lt (Char.ofUInt8 b) = .to .done
  | _, rfl => by decide
public
theorem ltLt : ∀ b, b = 0x3C → isPlain b ∧ step .lt (Char.ofUInt8 b) = .to .eqOnly
  | _, rfl => by decide
/-- After `<`: none of `=`, `<`, `:` and `%`. -/
public
theorem lt_stop : ∀ b, isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25 →
    isPlain b ∧ step .lt (Char.ofUInt8 b) = .stop :=
  all _ (by decide +kernel)
/-- After `<<`: no `=`. -/
public
theorem ltLt_stop : ∀ b, isPlain b && b != 0x3D → isPlain b ∧ step .eqOnly (Char.ofUInt8 b) = .stop :=
  all _ (by decide +kernel)

end Plain
