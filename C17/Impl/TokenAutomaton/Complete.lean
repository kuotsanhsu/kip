module

public import C17.Impl.TokenAutomaton
import C17.Impl.Automaton.Words
import C17.Impl.CharactersLexer
public import C17.Theory.PreprocessingToken

/-! # The automaton of preprocessing tokens reads every word

Kind by kind, along the grammar, to a state that accepts. -/

namespace Token

variable {q r : State} {c d : Char} {u v w : List Char} {p : Step State}

public
theorem read_cons (hc : step q c = .to r) (hw : read r w = p) : read q (c :: w) = p :=
  (congrArg (w.foldl automaton.next ·) hc).trans hw

public
theorem read_trans (hu : read q u = .to r) (hv : read r v = p) : read q (u ++ v) = p :=
  List.foldl_append.trans $ (congrArg (v.foldl automaton.next ·) hu).trans hv

/-! ### Escapes -/

theorem read_digits {k} (hc : step q c = .past k r) (hv : ∀ y ∈ v, HexadecimalDigit y)
    (hl : v.length = (k - 1).toNat + 1) : read q (c :: v) = .to r :=
  (congrArg (v.foldl automaton.next ·) hc).trans (automaton.foldl_digits hv hl)

/-- A universal character name leads from `q` to `r`, by a backslash state `b`. -/
theorem read_ucn {b} (hq : step q '\\' = .to b) (hu : step b 'u' = .past 4 r) (hU : step b 'U' = .past 8 r) :
    ∀ {w}, UniversalCharacterName w → read q w = .to r
  | _, .u _ h => let ⟨h, hl⟩ := HexQuad.iff.mp h; read_cons hq $ read_digits hu h hl
  | _, .U _ _ h₁ h₂ =>
    let ⟨h₁, hl₁⟩ := HexQuad.iff.mp h₁
    let ⟨h₂, hl₂⟩ := HexQuad.iff.mp h₂
    read_cons hq $ read_digits hU (List.forall_mem_append.mpr ⟨h₁, h₂⟩) (by simp [hl₁, hl₂])

/-- An escape sequence leads from `q` to `r`, by a backslash state `b`. -/
theorem read_escape {b} (hq : step q '\\' = .to b) (hb : step b = escape r)
    (hr : ∀ {c}, HexadecimalDigit c → step r c = .to r) : ∀ {w}, EscapeSequence w → read q w = .to r
  | _, .simple _ ⟨_, (h : SimpleEscapeChar _), e⟩ => e ▸ read_cons hq (read_cons (hb ▸ ite_eq_left (.inl h)) rfl)
  | _, .octal _ (.one _ h) => read_cons hq $ one h rfl
  | _, .octal _ (.two _ _ h h₁) => read_cons hq $ one h $ read_cons (hr h₁.hexadecimal) rfl
  | _, .octal _ (.three _ _ _ h h₁ h₂) =>
    read_cons hq $ one h $ read_cons (hr h₁.hexadecimal) $ read_cons (hr h₂.hexadecimal) rfl
  | _, .hex _ h => hex h
  | _, .ucn _ h => read_ucn hq (hb ▸ rfl) (hb ▸ rfl) h
where
  one {c w p} (h : OctalDigit c) (hw : read r w = p) : read b (c :: w) = p :=
    read_cons (hb ▸ ite_eq_left (.inr h)) hw
  hex : ∀ {w}, HexadecimalEscapeSequence w → read q w = .to r
    | _, .head _ h => read_cons hq $ read_digits (k := 1) (hb ▸ rfl) (List.forall_mem_singleton.mpr h) rfl
    | _, .tail _ _ h h' => read_trans (hex h) $ read_cons (hr h') rfl

theorem read_cChar (hq : ∀ {c}, CPlain c → step q c = .to .ch) (hb : step q '\\' = .to .chB) :
    CChar w → read q w = .to .ch
  | .inl ⟨_, h, e⟩ => e ▸ read_cons (hq h) rfl
  | .inr h => read_escape hb rfl (ite_eq_left ·.cPlain) h

theorem read_sChar : SChar w → read .str w = .to .str
  | .inl ⟨_, h, e⟩ => e ▸ read_cons (ite_eq_left h) rfl
  | .inr h => read_escape (b := .strB) rfl rfl (ite_eq_left ·.sPlain) h

theorem read_cChars : ∀ {w}, Plus CChar w → read .ch0 w = .to .ch
  | _, .single _ h    => read_cChar (ite_eq_left ·) rfl h
  | _, .tail _ _ h h' => read_trans (read_cChars h) (read_cChar (ite_eq_left ·) rfl h')

theorem read_sChars : ∀ {w}, Plus SChar w → read .str w = .to .str
  | _, .single _ h    => read_sChar h
  | _, .tail _ _ h h' => read_trans (read_sChars h) (read_sChar h')

/-! ### Identifiers and numbers -/

/-- The states that have read an identifier. -/
@[expose]
public
def isId : State → Bool | .id | .u | .u8 | .ul => true | _ => false

/-- The states that have read a pp-number. -/
@[expose]
public
def isNum : State → Bool | .num | .numE => true | _ => false

public
theorem isId_accept : ∀ q, isId q → accept q | .id, _ | .u, _ | .u8, _ | .ul, _ => rfl
public
theorem isNum_accept : ∀ q, isNum q → accept q | .num, _ | .numE, _ => rfl

/-- From `q`, `w` leads to one of the states `P`. -/
@[expose]
public
def Leads (P : State → Bool) (q : State) (w : List Char) : Prop := ∃ r, read q w = .to r ∧ P r

variable {P : State → Bool}

theorem Leads.one (h : step q c = .to r) (hr : P r) : Leads P q [c] := ⟨r, read_cons h rfl, hr⟩

public
theorem Leads.append : Leads P q u → (∀ r, P r → Leads P r v) → Leads P q (u ++ v)
  | ⟨_, hu, hr⟩, h => let ⟨r, hv, hr⟩ := h _ hr; ⟨r, read_trans hu hv, hr⟩

theorem Leads.lang (h : ∀ q, P q → accept q) : Leads P q w → automaton.Lang (.to q) w
  | ⟨r, e, hr⟩ => show automaton.accepts (read q w) from e ▸ h r hr

public
theorem isId_step (hc : Nondigit c ∨ Digit c) : ∀ q, isId q → Leads isId q [c] :=
  have ne {d} (hd : ¬(Nondigit d ∨ Digit d)) : c ≠ d := fun e => hd (e ▸ hc)
  have h₁ : c ≠ '"' := ne (by decide)
  have h₂ : c ≠ '\'' := ne (by decide)
  fun
  | .id, _ => Leads.one (ite_eq_left hc) rfl
  | .u8, _ | .ul, _ => Leads.one (show ite _ _ _ = Step.to .id by simp [idRest, *]) rfl
  | .u, _ =>
    if h : c = '8' then Leads.one (ite_eq_left h) rfl
    else Leads.one (show ite _ _ _ = Step.to .id by simp [idRest, *]) rfl

/-- Where an identifier stops. -/
public
theorem isId_stop (hc : ¬(Nondigit c ∨ Digit c)) (h₁ : c ≠ '"') (h₂ : c ≠ '\'') (h₃ : c ≠ '\\') :
    ∀ q, isId q → step q c = .stop :=
  have h : idRest c = .stop := (ite_eq_right hc).trans (ite_eq_right h₃)
  have hul := (ite_eq_right h₁).trans $ (ite_eq_right h₂).trans h
  fun
  | .id, _ => h
  | .u8, _ => (ite_eq_right h₁).trans h
  | .ul, _ => hul
  | .u, _ => (ite_eq_right fun e : c = '8' => hc $ .inr $ e ▸ by decide).trans hul

theorem isId_ucn (h : UniversalCharacterName w) : ∀ q, isId q → Leads isId q w
  | .id, _ | .u, _ | .u8, _ | .ul, _ => ⟨.id, read_ucn rfl rfl rfl h, rfl⟩

public
theorem isId_identifier : ∀ {w}, Identifier w → Leads isId .start w
  | _, .nondigit _ (.inl ⟨c, h, rfl⟩) =>
    if h₁ : c = 'u' then Leads.one (ite_eq_left h₁) rfl
    else if h₂ : c = 'U' ∨ c = 'L' then Leads.one (show ite _ _ _ = Step.to .ul by simp [h₁, h₂]) rfl
    else Leads.one (show ite _ _ _ = Step.to .id by simp [*]) rfl
  | _, .nondigit _ (.inr h) => ⟨.id, read_ucn rfl rfl rfl h, rfl⟩
  | _, .tail_nondigit _ _ h (.inl ⟨_, h', rfl⟩) => Leads.append (isId_identifier h) (isId_step $ .inl h')
  | _, .tail_nondigit _ _ h (.inr h') => Leads.append (isId_identifier h) (isId_ucn h')
  | _, .tail_digit _ _ h h' => Leads.append (isId_identifier h) (isId_step $ .inr h')

public
theorem isNum_step (hc : (Digit c ∨ c = '.') ∨ Nondigit c) : ∀ q, isNum q → Leads isNum q [c] :=
  have ⟨r, h, hr⟩ : ∃ r, numRest c = .to r ∧ isNum r :=
    if h₁ : Digit c ∨ c = '.' then ⟨.num, ite_eq_left h₁, rfl⟩
    else if h₂ : ExponentChar c then ⟨.numE, by simp [numRest, h₁, h₂], rfl⟩
    else ⟨.num, by simp [numRest, h₁, h₂, hc.resolve_left h₁], rfl⟩
  fun
  | .num, _ => Leads.one h hr
  | .numE, _ =>
    if h' : Sign c then Leads.one (ite_eq_left h') rfl
    else Leads.one ((ite_eq_right h').trans h) hr

/-- Where a pp-number stops. -/
public
theorem isNum_stop (hc : ¬(Nondigit c ∨ Digit c)) (h₁ : c ≠ '.') (h₂ : c ≠ '\\') (hs : ¬Sign c) :
    ∀ q, isNum q → step q c = .stop :=
  have h : numRest c = .stop :=
    (ite_eq_right $ Or.rec (hc ∘ .inr) h₁).trans $ (ite_eq_right $ hc ∘ .inl ∘ ExponentChar.nondigit).trans $
      (ite_eq_right $ hc ∘ .inl).trans $ ite_eq_right h₂
  fun
  | .num, _ => h
  | .numE, _ => (ite_eq_right hs).trans h

theorem isNum_ucn (h : UniversalCharacterName w) : ∀ q, isNum q → Leads isNum q w
  | .num, _ | .numE, _ => ⟨.num, read_ucn rfl rfl rfl h, rfl⟩

theorem isNum_sign (hc : ExponentChar c) (hd : Sign d) : ∀ q, isNum q → Leads isNum q [c, d]
  | .num, _ | .numE, _ =>
    have : step _ c = .to .numE := by obtain rfl | rfl | rfl | rfl := hc <;> rfl
    ⟨.num, read_cons this $ read_cons (ite_eq_left hd) rfl, rfl⟩

public
theorem isNum_number : ∀ {w}, PPNumber w → Leads isNum .start w
  | _, .digit d h =>
    have h₁ : d ≠ 'u' := CharClass.ne h
    have h₂ : ¬(d = 'U' ∨ d = 'L') := not_or.mpr ⟨CharClass.ne h, CharClass.ne h⟩
    have h₃ : ¬Nondigit d := CharSet.Disjoint.elim (by decide +kernel) (CharClass.mem d h) ∘ CharClass.mem d
    Leads.one (show ite _ _ _ = Step.to .num by simp [*]) rfl
  | _, .dot_digit _ h => ⟨.num, read_cons (r := .dot) rfl $ read_cons (ite_eq_left h) rfl, rfl⟩
  | _, .tail_digit _ _ h h' => Leads.append (isNum_number h) (isNum_step $ .inl $ .inl h')
  | _, .tail_nondigit _ _ h (.inl ⟨_, h', rfl⟩) => Leads.append (isNum_number h) (isNum_step $ .inr h')
  | _, .tail_nondigit _ _ h (.inr h') => Leads.append (isNum_number h) (isNum_ucn h')
  | _, .tail_sign _ _ _ h hc hd => Leads.append (isNum_number h) (isNum_sign hc hd)
  | _, .tail_dot _ h => Leads.append (isNum_number h) (isNum_step $ .inl $ .inr rfl)

/-- **The automaton reads every word.** -/
public
theorem complete : Word w → automaton.Lang (.to .start) w
  | .inl h => (isId_identifier h).lang isId_accept
  | .inr $ .inr $ .inl $ .mk p s hs =>
    have hp : read .start (p ++ ['\'']) = .to .ch0 := match p with
      | none | some ⟨_, .inl rfl⟩ | some ⟨_, .inr $ .inl rfl⟩ | some ⟨_, .inr $ .inr rfl⟩ => rfl
    done hp $ read_trans (read_cChars hs) rfl
  | .inr $ .inr $ .inr $ .inl $ .mk p s =>
    have hp : read .start (p ++ ['"']) = .to .str := match p with
      | none | some ⟨_, .u8⟩ | some ⟨_, .u⟩ | some ⟨_, .U⟩ | some ⟨_, .L⟩ => rfl
    have hs : read .str s = .to .str := match s with
      | none => rfl
      | some ⟨_, hs⟩ => read_sChars hs
    done hp $ read_trans hs rfl
  | .inr $ .inl h => (isNum_number h).lang isNum_accept
  | .inr $ .inr $ .inr $ .inr h =>
    (show ∀ w ∈ punctuatorWords, automaton.accepts (read .start w) by decide +kernel) w (Punctuator.iff_mem.mp h)
where
  done {u v d q} (hu : read .start (u ++ [d]) = .to q) (hv : read q v = .to .done) :
      automaton.Lang (.to .start) (u ++ d :: v) :=
    have : read .start (u ++ d :: v) = .to .done := u.append_cons d v ▸ read_trans hu hv
    show automaton.accepts (read .start (u ++ d :: v)) from this ▸ rfl

end Token
