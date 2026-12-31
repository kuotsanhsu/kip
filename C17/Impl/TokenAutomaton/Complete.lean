module

public import C17.Impl.TokenAutomaton
import C17.Impl.CharactersLexer
public import C17.Theory.PreprocessingToken

/-! # The automaton of preprocessing tokens reads every word

Kind by kind, along the grammar, to a state that accepts. -/

namespace Token

variable {q r : State} {c d : Char} {u v w : List Char} {o : Option State}

public
theorem foldlM_cons (hc : step q c = some r) (hw : w.foldlM step r = o) : (c :: w).foldlM step q = o :=
  (congrArg (· >>= w.foldlM step) hc).trans hw

public
theorem foldlM_pair (h : step q c >>= (step · d) = some r) : [c, d].foldlM step q = some r :=
  let ⟨_, hc, hd⟩ := Option.bind_eq_some_iff.mp h
  foldlM_cons hc $ foldlM_cons hd rfl

public
theorem foldlM_trans (hu : u.foldlM step q = some r) (hv : v.foldlM step r = o) : (u ++ v).foldlM step q = o :=
  List.foldlM_append.trans (hu ▸ hv)

/-! ### Escapes -/

/-- Every backslash state reads a universal character name alike. -/
theorem foldlM_ucn {b} (hq : step q '\\' = some b) (hw : UniversalCharacterName w)
    (hb : (b, r) ∈ [(.idB, .id), (.numB, .num), (.chB, .ch), (.strB, .str)] := by simp) :
    w.foldlM step q = some r := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hb
  all_goals exact match hw with
    | .u _ (.mk _ _ _ _ h₁ h₂ h₃ h₄) => foldlM_cons hq $ foldlM_cons rfl $
      foldlM_cons (ite_eq_left h₁) $ foldlM_cons (ite_eq_left h₂) $
      foldlM_cons (ite_eq_left h₃) $ foldlM_cons (ite_eq_left h₄) rfl
    | .U _ _ (.mk _ _ _ _ h₁ h₂ h₃ h₄) (.mk _ _ _ _ h₅ h₆ h₇ h₈) => foldlM_cons hq $ foldlM_cons rfl $
      foldlM_cons (ite_eq_left h₁) $ foldlM_cons (ite_eq_left h₂) $
      foldlM_cons (ite_eq_left h₃) $ foldlM_cons (ite_eq_left h₄) $
      foldlM_cons (ite_eq_left h₅) $ foldlM_cons (ite_eq_left h₆) $
      foldlM_cons (ite_eq_left h₇) $ foldlM_cons (ite_eq_left h₈) rfl

/-- An escape sequence leads from `q` to `r`, by a backslash state `b` and, after an `x`, by `x`. -/
theorem foldlM_escape {b x u₄ U₈} (hq : step q '\\' = some b) (hb : step b = escape r x u₄ U₈)
    (hx : step x = hex r) (hr : ∀ {c}, HexadecimalDigit c → step r c = some r)
    (hu : ∀ {w}, UniversalCharacterName w → w.foldlM step q = some r) :
    ∀ {w}, EscapeSequence w → w.foldlM step q = some r
  | _, .simple _ ⟨_, (h : SimpleEscapeChar _), e⟩ => by simp [e, hq, hb, escape, h]
  | _, .octal _ (.one _ h) => by simp [hq, hb, escape, h]
  | _, .octal _ (.two _ _ h h₁) => by simp [hq, hb, escape, h, hr h₁.hexadecimal]
  | _, .octal _ (.three _ _ _ h h₁ h₂) => by simp [hq, hb, escape, h, hr h₁.hexadecimal, hr h₂.hexadecimal]
  | _, .hex _ h => go h
  | _, .ucn _ h => hu h
where go : ∀ {w}, HexadecimalEscapeSequence w → w.foldlM step q = some r
  | _, .head _ h => by simp [hq, hb, hx, hex, h, show escape r x u₄ U₈ 'x' = some x from rfl]
  | _, .tail _ _ h h' => foldlM_trans (go h) (by simp [hr h'])

theorem foldlM_cChar (hq : ∀ {c}, CPlain c → step q c = some .ch) (hb : step q '\\' = some .chB) :
    CChar w → w.foldlM step q = some .ch
  | .inl ⟨_, h, e⟩ => e ▸ foldlM_cons (hq h) rfl
  | .inr h => foldlM_escape hb rfl rfl (ite_eq_left ·.cPlain) (foldlM_ucn hb ·) h

theorem foldlM_sChar : SChar w → w.foldlM step .str = some .str
  | .inl ⟨_, h, e⟩ => e ▸ foldlM_cons (ite_eq_left h) rfl
  | .inr h => foldlM_escape (r := .str) rfl rfl rfl (ite_eq_left ·.sPlain) (foldlM_ucn rfl ·) h

theorem foldlM_cChars : ∀ {w}, Plus CChar w → w.foldlM step .ch0 = some .ch
  | _, .single _ h    => foldlM_cChar (ite_eq_left ·) rfl h
  | _, .tail _ _ h h' => foldlM_trans (foldlM_cChars h) (foldlM_cChar (ite_eq_left ·) rfl h')

theorem foldlM_sChars : ∀ {w}, Plus SChar w → w.foldlM step .str = some .str
  | _, .single _ h    => foldlM_sChar h
  | _, .tail _ _ h h' => foldlM_trans (foldlM_sChars h) (foldlM_sChar h')

/-! ### Identifiers and numbers -/

/-- The states that have read an identifier. -/
def isId : State → Bool | .id | .u | .u8 | .ul => true | _ => false

/-- The states that have read a pp-number. -/
def isNum : State → Bool | .num | .numE => true | _ => false

variable {P P' : State → Bool}

theorem any_of (h : w.foldlM step q = some r) (hr : P r) : (w.foldlM step q).any P := h ▸ hr

theorem any_one (h : step q c = some r) (hr : P r) : ([c].foldlM step q).any P := any_of (foldlM_cons h rfl) hr

theorem any_mono (h : ∀ q, P q → P' q) (ho : o.any P) : o.any P' :=
  let ⟨q, e, hq⟩ := (Option.any_eq_true ..).mp ho
  e ▸ h q hq

theorem any_append (h : (u.foldlM step q).any P)
    (h' : ∀ r, P r → (v.foldlM step r).any P') : ((u ++ v).foldlM step q).any P' :=
  let ⟨r, hu, hr⟩ := (Option.any_eq_true ..).mp h
  List.foldlM_append (f := step) ▸ hu ▸ h' r hr

theorem isId_step (hc : Nondigit c ∨ Digit c) : ∀ q, isId q → ([c].foldlM step q).any isId :=
  have ne {d} (hd : ¬(Nondigit d ∨ Digit d)) : c ≠ d := fun e => hd (e ▸ hc)
  have h₁ : c ≠ '"' := ne (by decide)
  have h₂ : c ≠ '\'' := ne (by decide)
  fun
  | .id, _ => any_one (ite_eq_left hc) rfl
  | .u8, _ | .ul, _ => any_one (show ite _ _ _ = some .id by simp [idRest, *]) rfl
  | .u, _ =>
    if h : c = '8' then any_one (ite_eq_left h) rfl
    else any_one (show ite _ _ _ = some .id by simp [idRest, *]) rfl

theorem isId_ucn (h : UniversalCharacterName w) : ∀ q, isId q → (w.foldlM step q).any isId
  | .id, _ | .u, _ | .u8, _ | .ul, _ => any_of (foldlM_ucn (r := .id) rfl h) rfl

theorem isId_identifier : ∀ {w}, Identifier w → (w.foldlM step .start).any isId
  | _, .nondigit _ (.inl ⟨c, h, rfl⟩) =>
    if h₁ : c = 'u' then any_one (ite_eq_left h₁) rfl
    else if h₂ : c = 'U' ∨ c = 'L' then any_one (show ite _ _ _ = some .ul by simp [h₁, h₂]) rfl
    else any_one (show ite _ _ _ = some .id by simp [*]) rfl
  | _, .nondigit _ (.inr h) => any_of (foldlM_ucn (r := .id) rfl h) rfl
  | _, .tail_nondigit _ _ h (.inl ⟨_, h', rfl⟩) => any_append (isId_identifier h) (isId_step $ .inl h')
  | _, .tail_nondigit _ _ h (.inr h') => any_append (isId_identifier h) (isId_ucn h')
  | _, .tail_digit _ _ h h' => any_append (isId_identifier h) (isId_step $ .inr h')

theorem isNum_step (hc : (Digit c ∨ c = '.') ∨ Nondigit c) : ∀ q, isNum q → ([c].foldlM step q).any isNum :=
  have ⟨r, h, hr⟩ : ∃ r, numRest c = some r ∧ isNum r :=
    if h₁ : Digit c ∨ c = '.' then ⟨.num, ite_eq_left h₁, rfl⟩
    else if h₂ : ExponentChar c then ⟨.numE, by simp [numRest, h₁, h₂], rfl⟩
    else ⟨.num, by simp [numRest, h₁, h₂, hc.resolve_left h₁], rfl⟩
  fun
  | .num, _ => any_one h hr
  | .numE, _ =>
    if h' : Sign c then any_one (ite_eq_left h') rfl
    else any_one ((ite_eq_right h').trans h) hr

theorem isNum_ucn (h : UniversalCharacterName w) : ∀ q, isNum q → (w.foldlM step q).any isNum
  | .num, _ | .numE, _ => any_of (foldlM_ucn (r := .num) rfl h) rfl

theorem isNum_sign (hc : ExponentChar c) (hd : Sign d) : ∀ q, isNum q → ([c, d].foldlM step q).any isNum
  | .num, _ | .numE, _ =>
    have : step _ c = some .numE := by obtain rfl | rfl | rfl | rfl := hc <;> rfl
    any_of (foldlM_cons this $ foldlM_cons (ite_eq_left hd) rfl) rfl

theorem isNum_number : ∀ {w}, PPNumber w → (w.foldlM step .start).any isNum
  | _, .digit d h =>
    have h₁ : d ≠ 'u' := CharClass.ne h
    have h₂ : ¬(d = 'U' ∨ d = 'L') := not_or.mpr ⟨CharClass.ne h, CharClass.ne h⟩
    have h₃ : ¬Nondigit d := CharSet.Disjoint.elim (by decide +kernel) (CharClass.mem d h) ∘ CharClass.mem d
    any_one (show ite _ _ _ = some .num by simp [*]) rfl
  | _, .dot_digit _ h => any_of (foldlM_cons (r := .dot) rfl $ foldlM_cons (ite_eq_left h) rfl) rfl
  | _, .tail_digit _ _ h h' => any_append (isNum_number h) (isNum_step $ .inl $ .inl h')
  | _, .tail_nondigit _ _ h (.inl ⟨_, h', rfl⟩) => any_append (isNum_number h) (isNum_step $ .inr h')
  | _, .tail_nondigit _ _ h (.inr h') => any_append (isNum_number h) (isNum_ucn h')
  | _, .tail_sign _ _ _ h hc hd => any_append (isNum_number h) (isNum_sign hc hd)
  | _, .tail_dot _ h => any_append (isNum_number h) (isNum_step $ .inl $ .inr rfl)

/-- **The automaton reads every word.** -/
public
theorem complete : Word w → automaton.Lang .start w
  | .inl h => any_mono (fun | .id, _ | .u, _ | .u8, _ | .ul, _ => rfl) (isId_identifier h)
  | .inr $ .inr $ .inl $ .mk p s hs =>
    have hp : (p ++ ['\'']).foldlM step .start = some .ch0 := match p with
      | none | some ⟨_, .inl rfl⟩ | some ⟨_, .inr $ .inl rfl⟩ | some ⟨_, .inr $ .inr rfl⟩ => rfl
    any_of (List.append_cons _ '\'' _ ▸ foldlM_trans hp (foldlM_trans (foldlM_cChars hs) rfl)) (r := .done) rfl
  | .inr $ .inr $ .inr $ .inl $ .mk p s =>
    have hp : (p ++ ['"']).foldlM step .start = some .str := match p with
      | none | some ⟨_, .u8⟩ | some ⟨_, .u⟩ | some ⟨_, .U⟩ | some ⟨_, .L⟩ => rfl
    have hs : (s : List Char).foldlM step .str = some .str := match s with
      | none => rfl
      | some ⟨_, hs⟩ => foldlM_sChars hs
    any_of (List.append_cons _ '"' _ ▸ foldlM_trans hp (foldlM_trans hs rfl)) (r := .done) rfl
  | .inr $ .inl h => any_mono (fun | .num, _ | .numE, _ => rfl) (isNum_number h)
  | .inr $ .inr $ .inr $ .inr h =>
    (show ∀ w ∈ punctuatorWords, (w.foldlM step .start).any accept by decide +kernel) w (Punctuator.iff_mem.mp h)

end Token
