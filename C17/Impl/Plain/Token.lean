module

public import C17.Impl.Plain.Classes
public import C17.Impl.TokenAutomaton.Complete
import C17.Impl.CharactersLexer
import C17.Theory.PreprocessingToken

/-! # What the automaton of preprocessing tokens does at plain bytes

Identifiers and numbers go on and stop as `C17.Impl.TokenAutomaton.Complete` proves of characters.
Elsewhere a class of bytes decides a branch of `Token.step` by what it leaves out (`Plain.ne`). Only
the bytes that start punctuators are gone through one by one. -/

open Token (State step Leads isId isNum)

namespace Plain

variable {P : UInt8 → Bool} {b : UInt8}

/-- A plain byte that starts a preprocessing token but no comment, literal or header name. -/
public
abbrev Starts (b : UInt8) : Prop := isPlain b ∧
  (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') ∧ Char.ofUInt8 b ≠ '<'
public
theorem Starts.not_header {b w} (h : Starts b) : ¬HeaderName (Char.ofUInt8 b :: w) :=
  HeaderName.not_start h.right.right h.right.left.right.right

theorem Starts.of (h : P b) (hp : isPlain b) (hq : (P 0x2F || P 0x27 || P 0x22 || P 0x3C) = false) : Starts b :=
  have ⟨hq, h₄⟩ := Bool.or_eq_false_iff.mp hq
  have ⟨hq, h₃⟩ := Bool.or_eq_false_iff.mp hq
  have ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.mp hq
  ⟨hp, ⟨ne h h₁, ne h h₂, ne h h₃⟩, ne h h₄⟩

/-! ## Identifiers and preprocessing numbers -/

theorem not_ident (h : isIdent b = false) : ¬(Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b)) :=
  Bool.eq_false_iff.mp h ∘ (ident_iff b).mpr

public
theorem nondigit b (h : isNondigit b) : Starts b ∧ Leads isId .start [Char.ofUInt8 b] :=
  ⟨.of h (plain_of_ident b $ Bool.or_eq_true_iff.mpr $ .inl h) rfl,
    Token.isId_identifier $ .nondigit _ $ .inl ⟨_, (nondigit_iff b).mp h, rfl⟩⟩
public
theorem ident b (h : isIdent b) : ∀ q, isId q → Leads isId q [Char.ofUInt8 b] := Token.isId_step $ (ident_iff b).mp h
public
theorem ident_stop b (h : identStop b) (h' : isIdent b = false) :
    isPlain b ∧ ∀ q, isId q → step q (Char.ofUInt8 b) = .stop :=
  ⟨and_left h, Token.isId_stop (not_ident h') (ne h rfl) (ne h rfl) (ne h rfl)⟩

public
theorem digit b (h : isDigit b) : Starts b ∧ Leads isNum .start [Char.ofUInt8 b] :=
  ⟨.of h (plain_of_ident b $ Bool.or_eq_true_iff.mpr $ .inr h) rfl,
    Token.isNum_number $ .digit _ $ (digit_iff b).mp h⟩
public
theorem number b (h : isNumber b) : ∀ q, isNum q → Leads isNum q [Char.ofUInt8 b] :=
  Token.isNum_step $ match Bool.or_eq_true_iff.mp h with
    | .inl h => ((ident_iff b).mp h).elim .inr (.inl ∘ .inl)
    | .inr h => .inl $ .inr $ eq_of_beq h ▸ rfl
public
theorem number_stop b (h : numberStop b) (h' : isNumber b = false) :
    isPlain b ∧ ∀ q, isNum q → step q (Char.ofUInt8 b) = .stop :=
  ⟨and_left $ and_left h,
    Token.isNum_stop (not_ident (Bool.or_eq_false_iff.mp h').left) (ne_of_not h' rfl) (ne h rfl) $
      Or.rec (ne h rfl) (ne h rfl)⟩

/-! ## Literals -/

public
theorem str b (h : isSChar b) : step .str (Char.ofUInt8 b) = .to .str := ite_eq_left ⟨ne h rfl, ne h rfl, ne h rfl⟩
public
theorem ch0 b (h : isCChar b) : step .ch0 (Char.ofUInt8 b) = .to .ch := ite_eq_left ⟨ne h rfl, ne h rfl, ne h rfl⟩
public
theorem ch b (h : isCChar b) : step .ch (Char.ofUInt8 b) = .to .ch := ite_eq_left ⟨ne h rfl, ne h rfl, ne h rfl⟩

/-! ## Punctuators -/

/-- The states after the first byte of a punctuator. -/
@[expose]
public
def isPunct1 : State → Bool
  | .done | .eqOnly | .minus | .plus | .amp | .pipe | .pct | .gt | .hash | .colon => true
  | _ => false
public
theorem isPunct1_accept : ∀ q, isPunct1 q → Token.accept q
  | .done, _ | .eqOnly, _ | .minus, _ | .plus, _ | .amp, _ | .pipe, _ | .pct, _ | .gt, _ | .hash, _ | .colon, _ => rfl

public
theorem punct b (h : isPunct b) : Starts b ∧ Leads isPunct1 .start [Char.ofUInt8 b] := by
  revert h
  fun_cases isPunct b <;> first | exact fun _ => ⟨.of (P := isPunct) rfl rfl rfl, _, rfl, rfl⟩ | nofun
public
theorem solo b (h : isSolo b) : Starts b ∧ step .start (Char.ofUInt8 b) = .to .done := by
  revert h
  fun_cases isSolo b <;> first | exact fun _ => ⟨.of (P := isSolo) rfl rfl rfl, rfl⟩ | nofun

public
theorem punct_stop b (h : punctStop b) : isPlain b ∧ ∀ q, isPunct1 q → step q (Char.ofUInt8 b) = .stop :=
  ⟨and_left h, fun
    | .done, _ => rfl
    | .eqOnly, _ | .hash, _ | .colon, _ => ite_eq_right (ne h rfl)
    | .plus, _ | .amp, _ | .pipe, _ => ite_eq_right $ Or.rec (ne h rfl) (ne h rfl)
    | .minus, _ => ite_eq_right $ Or.rec (ne h rfl) $ Or.rec (ne h rfl) (ne h rfl)
    | .gt, _ => (ite_eq_right $ ne h rfl).trans $ ite_eq_right $ ne h rfl
    | .pct, _ => (ite_eq_right $ Or.rec (ne h rfl) (ne h rfl)).trans $ ite_eq_right $ ne h rfl⟩

/-- `a b` is a punctuator that nothing continues, and `b` is plain. -/
public
abbrev Punct2 (a b : UInt8) : Prop :=
  isPlain b ∧ Token.automaton.next (step .start (Char.ofUInt8 a)) (Char.ofUInt8 b) = .to .done

public
theorem punct2 {a b : UInt8} (h : isPunct2Max a b) : Punct2 a b := by
  simp only [isPunct2Max, isEqMax, isGtMax, isTwiceMax, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩ := h
  all_goals repeat first | subst h; exact ⟨rfl, rfl⟩ | obtain h | h := h

public
theorem dot : ∀ b, b = 0x2E → Starts b ∧ step .start (Char.ofUInt8 b) = .to .dot
  | _, rfl => ⟨by decide, rfl⟩
public
theorem dot_stop b (h : dotStop b) : isPlain b ∧ step .dot (Char.ofUInt8 b) = .stop :=
  have hd : isDigit b = false := Bool.not_inj (y := false) $ and_right $ and_left h
  ⟨and_left $ and_left h,
    (ite_eq_right $ Bool.eq_false_iff.mp hd ∘ (digit_iff b).mpr).trans $ ite_eq_right $ ne h rfl⟩
public
theorem lt : ∀ b, b = 0x3C → isPlain b ∧ (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') ∧
    step .start (Char.ofUInt8 b) = .to .lt
  | _, rfl => ⟨rfl, by decide, rfl⟩
public
theorem ltEq : ∀ b, b = 0x3D → isPlain b ∧ step .lt (Char.ofUInt8 b) = .to .done
  | _, rfl => ⟨rfl, rfl⟩
public
theorem ltLt : ∀ b, b = 0x3C → isPlain b ∧ step .lt (Char.ofUInt8 b) = .to .eqOnly
  | _, rfl => ⟨rfl, rfl⟩
public
theorem lt_stop b (h : ltStop b) : isPlain b ∧ step .lt (Char.ofUInt8 b) = .stop :=
  ⟨and_left $ and_left $ and_left $ and_left h,
    (ite_eq_right $ ne h rfl).trans $ ite_eq_right $ Or.rec (ne h rfl) $ Or.rec (ne h rfl) (ne h rfl)⟩
public
theorem ltLt_stop b (h : ltLtStop b) : isPlain b ∧ step .eqOnly (Char.ofUInt8 b) = .stop :=
  ⟨and_left h, ite_eq_right $ ne h rfl⟩

end Plain
