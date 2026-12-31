module

public import C17.Impl.Automaton
public import C17.Impl.PPTokenBase
public import C17.Impl.CharactersLexer
public import C17.Theory.PreprocessingToken

/-! # One automaton for preprocessing tokens (6.4)

Every kind but header names and the last (`Word`), read together: no character is read again
because one kind did not match. The automaton reads exactly those words (`lang_iff`): each state
says what it has read (`Read`), which each character keeps (`read_step`), and every word leads to
a state that accepts (`reads_word`). -/

namespace Token

/-- The states. `idB`, `numB`, `chB` and `strB` have read a backslash, `chX` and `strX` an `x` after
it; `idU4` lacks four hexadecimal digits of a universal character name; `done` has read a token that
nothing continues. -/
public
inductive State where
  | start | id | u | u8 | ul | idB | num | numE | numB | ch0 | ch | chB | chX | str | strB
  | strX | idU1 | idU2 | idU3 | idU4 | idU5 | idU6 | idU7 | idU8 | numU1 | numU2 | numU3 | numU4
  | numU5 | numU6 | numU7 | numU8 | chU1 | chU2 | chU3 | chU4 | chU5 | chU6 | chU7 | chU8
  | strU1 | strU2 | strU3 | strU4 | strU5 | strU6 | strU7 | strU8 | done | eqOnly | dot | dot2
  | minus | plus | amp | pipe | pct | pctC | pctCP | lt | gt | hash | colon
  deriving DecidableEq

/-- After the first character of a punctuator, other than `.`. -/
@[expose, inline]
public
def punctuatorStart (c : Char) : Option State :=
  if c = '(' ∨ c = ')' ∨ c = ';' ∨ c = ',' ∨ c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = '~' ∨ c = '?' then
    some .done
  else if c = '=' ∨ c = '*' ∨ c = '/' ∨ c = '!' ∨ c = '^' then some .eqOnly
  else if c = '-' then some .minus
  else if c = '+' then some .plus
  else if c = '&' then some .amp
  else if c = '|' then some .pipe
  else if c = '<' then some .lt
  else if c = '>' then some .gt
  else if c = '#' then some .hash
  else if c = ':' then some .colon
  else if c = '%' then some .pct
  else none

@[expose, inline]
public
def idRest (c : Char) : Option State :=
  if Nondigit c ∨ Digit c then some .id
  else if c = '\\' then some .idB
  else none

@[expose, inline]
public
def numRest (c : Char) : Option State :=
  if Digit c ∨ c = '.' then some .num
  else if ExponentChar c then some .numE
  else if Nondigit c then some .num
  else if c = '\\' then some .numB
  else none

/-- After a backslash in quotes: back to `q`, or on to a hexadecimal escape sequence or a universal
character name. -/
@[expose, inline]
public
def escape (q x u₄ U₈ : State) (c : Char) : Option State :=
  if SimpleEscapeChar c ∨ OctalDigit c then some q
  else if c = 'x' then some x
  else if c = 'u' then some u₄
  else if c = 'U' then some U₈
  else none

/-- After a backslash out of quotes: on to a universal character name. -/
@[expose, inline]
public
def ucn (u₄ U₈ : State) (c : Char) : Option State :=
  if c = 'u' then some u₄
  else if c = 'U' then some U₈
  else none

@[expose, inline]
public
def hex (q : State) (c : Char) : Option State := if HexadecimalDigit c then some q else none

@[expose, inline]
public
def step : State → Char → Option State
  | .start => fun c =>
    if c = 'u' then some .u
    else if c = 'U' ∨ c = 'L' then some .ul
    else if Nondigit c then some .id
    else if Digit c then some .num
    else if c = '"' then some .str
    else if c = '\'' then some .ch0
    else if c = '\\' then some .idB
    else if c = '.' then some .dot
    else punctuatorStart c
  | .u => fun c =>
    if c = '8' then some .u8
    else if c = '"' then some .str
    else if c = '\'' then some .ch0
    else idRest c
  | .u8 => fun c =>
    if c = '"' then some .str
    else idRest c
  | .ul => fun c =>
    if c = '"' then some .str
    else if c = '\'' then some .ch0
    else idRest c
  | .numE => fun c =>
    if Sign c then some .num
    else numRest c
  | .ch0 => fun c =>
    if CPlain c then some .ch
    else if c = '\\' then some .chB
    else none
  | .ch => fun c =>
    if CPlain c then some .ch
    else if c = '\\' then some .chB
    else if c = '\'' then some .done
    else none
  | .str => fun c =>
    if SPlain c then some .str
    else if c = '\\' then some .strB
    else if c = '"' then some .done
    else none
  | .id     => idRest
  | .num    => numRest
  | .idB    => ucn .idU4 .idU8
  | .numB   => ucn .numU4 .numU8
  | .chB    => escape .ch .chX .chU4 .chU8
  | .strB   => escape .str .strX .strU4 .strU8
  | .chX    => hex .ch
  | .strX   => hex .str
  | .idU1   => hex .id
  | .idU2   => hex .idU1
  | .idU3   => hex .idU2
  | .idU4   => hex .idU3
  | .idU5   => hex .idU4
  | .idU6   => hex .idU5
  | .idU7   => hex .idU6
  | .idU8   => hex .idU7
  | .numU1  => hex .num
  | .numU2  => hex .numU1
  | .numU3  => hex .numU2
  | .numU4  => hex .numU3
  | .numU5  => hex .numU4
  | .numU6  => hex .numU5
  | .numU7  => hex .numU6
  | .numU8  => hex .numU7
  | .chU1   => hex .ch
  | .chU2   => hex .chU1
  | .chU3   => hex .chU2
  | .chU4   => hex .chU3
  | .chU5   => hex .chU4
  | .chU6   => hex .chU5
  | .chU7   => hex .chU6
  | .chU8   => hex .chU7
  | .strU1  => hex .str
  | .strU2  => hex .strU1
  | .strU3  => hex .strU2
  | .strU4  => hex .strU3
  | .strU5  => hex .strU4
  | .strU6  => hex .strU5
  | .strU7  => hex .strU6
  | .strU8  => hex .strU7
  | .done   => fun _ => none
  | .eqOnly => fun c => if c = '=' then some .done else none
  | .dot    => fun c => if Digit c then some .num else if c = '.' then some .dot2 else none
  | .dot2   => fun c => if c = '.' then some .done else none
  | .minus  => fun c => if c = '>' ∨ c = '-' ∨ c = '=' then some .done else none
  | .plus   => fun c => if c = '+' ∨ c = '=' then some .done else none
  | .amp    => fun c => if c = '&' ∨ c = '=' then some .done else none
  | .pipe   => fun c => if c = '|' ∨ c = '=' then some .done else none
  | .pct    => fun c => if c = '=' ∨ c = '>' then some .done else if c = ':' then some .pctC else none
  | .pctC   => fun c => if c = '%' then some .pctCP else none
  | .pctCP  => fun c => if c = ':' then some .done else none
  | .lt     => fun c => if c = '<' then some .eqOnly else if c = '=' ∨ c = ':' ∨ c = '%' then some .done else none
  | .gt     => fun c => if c = '>' then some .eqOnly else if c = '=' then some .done else none
  | .hash   => fun c => if c = '#' then some .done else none
  | .colon  => fun c => if c = '>' then some .done else none

@[expose, inline]
public
def accept : State → Bool
  | .id | .u | .u8 | .ul | .num | .numE | .done | .eqOnly | .dot | .minus | .plus | .amp | .pipe
  | .pct | .pctC | .lt | .gt | .hash | .colon => true
  | _ => false

@[expose, inline]
public
def final : State → Bool | .done => true | _ => false

@[expose, inline]
public
def automaton : Automaton State where
  step
  accept
  final
  final_ok {q} h _ := match q, h with | .done, _ => rfl

/-! ## What each state has read -/

/-- Every kind of preprocessing token but header names and the last. -/
public
abbrev Word (w : List Char) : Prop :=
  Identifier w ∨ PPNumber w ∨ CharacterConstant w ∨ StringLiteral w ∨ Punctuator w

/-- The states that have read an identifier. -/
def isId : State → Bool | .id | .u | .u8 | .ul => true | _ => false

/-- The states that have read a pp-number. -/
def isNum : State → Bool | .num | .numE => true | _ => false

/-- `B`, then a universal character name that lacks its last `i` hexadecimal digits. -/
def Ucn (B : List Char → Prop) (i : Nat) (u : List Char) : Prop :=
  ∀ h, (∀ y ∈ h, HexadecimalDigit y) → h.length = i → Concat B UniversalCharacterName (u ++ h)

/-- Nothing, or an identifier. -/
def IdPre (s : List Char) : Prop := s = [] ∨ Identifier s

/-- An opened character constant, up to the end of a *c-char*. -/
def CharPre (u : List Char) : Prop := ∃ (p : Opt CharPrefix) (s : List Char), Star CChar s ∧ u = p ++ '\'' :: s

/-- An opened string literal, up to the end of an *s-char*. -/
def StrPre (u : List Char) : Prop := ∃ (p : Opt EncodingPrefix) (s : List Char), Star SChar s ∧ u = p ++ '"' :: s

/-- The punctuators that only `=` can lengthen. -/
def eqWords : List (List Char) := [['='], ['*'], ['/'], ['!'], ['^'], ['<', '<'], ['>', '>']]

def Read : State → List Char → Prop
  | .start  => (· = [])
  | .id     => Identifier
  | .u      => (· = ['u'])
  | .u8     => (· = ['u', '8'])
  | .ul     => fun u => u = ['U'] ∨ u = ['L']
  | .idB    => Concat IdPre (· = ['\\'])
  | .num    => PPNumber
  | .numE   => Concat PPNumber (Single ExponentChar)
  | .numB   => Concat PPNumber (· = ['\\'])
  | .ch0    => fun u => ∃ p : Opt CharPrefix, u = p ++ ['\'']
  | .ch     => fun u => ∃ (p : Opt CharPrefix) (s : List Char), Plus CChar s ∧ u = p ++ '\'' :: s
  | .chB    => Concat CharPre (· = ['\\'])
  | .chX    => Concat CharPre (· = ['\\', 'x'])
  | .str    => StrPre
  | .strB   => Concat StrPre (· = ['\\'])
  | .strX   => Concat StrPre (· = ['\\', 'x'])
  | .idU1   => Ucn IdPre 1
  | .idU2   => Ucn IdPre 2
  | .idU3   => Ucn IdPre 3
  | .idU4   => Ucn IdPre 4
  | .idU5   => Ucn IdPre 5
  | .idU6   => Ucn IdPre 6
  | .idU7   => Ucn IdPre 7
  | .idU8   => Ucn IdPre 8
  | .numU1  => Ucn PPNumber 1
  | .numU2  => Ucn PPNumber 2
  | .numU3  => Ucn PPNumber 3
  | .numU4  => Ucn PPNumber 4
  | .numU5  => Ucn PPNumber 5
  | .numU6  => Ucn PPNumber 6
  | .numU7  => Ucn PPNumber 7
  | .numU8  => Ucn PPNumber 8
  | .chU1   => Ucn CharPre 1
  | .chU2   => Ucn CharPre 2
  | .chU3   => Ucn CharPre 3
  | .chU4   => Ucn CharPre 4
  | .chU5   => Ucn CharPre 5
  | .chU6   => Ucn CharPre 6
  | .chU7   => Ucn CharPre 7
  | .chU8   => Ucn CharPre 8
  | .strU1  => Ucn StrPre 1
  | .strU2  => Ucn StrPre 2
  | .strU3  => Ucn StrPre 3
  | .strU4  => Ucn StrPre 4
  | .strU5  => Ucn StrPre 5
  | .strU6  => Ucn StrPre 6
  | .strU7  => Ucn StrPre 7
  | .strU8  => Ucn StrPre 8
  | .done   => Word
  | .eqOnly => (· ∈ eqWords)
  | .dot    => (· = ['.'])
  | .dot2   => (· = ['.', '.'])
  | .minus  => (· = ['-'])
  | .plus   => (· = ['+'])
  | .amp    => (· = ['&'])
  | .pipe   => (· = ['|'])
  | .pct    => (· = ['%'])
  | .pctC   => (· = ['%', ':'])
  | .pctCP  => (· = ['%', ':', '%'])
  | .lt     => (· = ['<'])
  | .gt     => (· = ['>'])
  | .hash   => (· = ['#'])
  | .colon  => (· = [':'])

section

variable {B L P : List Char → Prop} {u : List Char} {c d : Char} {r : State}

theorem Word.punctuator (h : u ∈ punctuatorWords) : Word u := .inr $ .inr $ .inr $ .inr $ Punctuator.iff_mem.mpr h

theorem mem_snoc {ws : List (List Char)} (hc : c = d) (h : u ++ [d] ∈ ws := by decide) : u ++ [c] ∈ ws :=
  hc ▸ h

theorem Word.snoc (hc : c = d) (h : u ++ [d] ∈ punctuatorWords := by decide) : Word (u ++ [c]) :=
  .punctuator $ mem_snoc hc h

theorem concat_snoc (h : B u) (hc : c = d) : Concat B (· = [d]) (u ++ [c]) := ⟨u, [c], h, hc ▸ rfl, rfl⟩

theorem of_concat (hP : ∀ {s x}, B s → L x → P (s ++ x)) : Concat B L u → P u
  | ⟨_, _, hs, hx, e⟩ => e ▸ hP hs hx

/-! ### Escapes -/

theorem hexQuad : ∀ {h}, (∀ y ∈ h, HexadecimalDigit y) → h.length = 4 → HexQuad h
  | [a, b, c, d], hh, _ => .mk a b c d (hh a $ by simp) (hh b $ by simp) (hh c $ by simp) (hh d $ by simp)

theorem Ucn.open4 : Concat B (· = ['\\']) u → Ucn B 4 (u ++ ['u'])
  | ⟨s, _, hs, rfl, e⟩, h, hh, hl => ⟨s, _, hs, .u h (hexQuad hh hl), by simp [e]⟩

theorem Ucn.open8 : Concat B (· = ['\\']) u → Ucn B 8 (u ++ ['U'])
  | ⟨s, _, hs, rfl, e⟩, h, hh, hl =>
    have h₁ := hexQuad (h := h.take 4) (fun _ => hh _ ∘ List.mem_of_mem_take) (by simp [hl])
    have h₂ := hexQuad (h := h.drop 4) (fun _ => hh _ ∘ List.mem_of_mem_drop) (by simp [hl])
    ⟨s, _, hs, .U _ _ h₁ h₂, by simp [e]⟩

theorem Ucn.snoc {i} (h : Ucn B (i + 1) u) (hc : HexadecimalDigit c) : Ucn B i (u ++ [c]) := fun x hx hl =>
  u.append_cons c x ▸ h (c :: x) (List.forall_mem_cons.mpr ⟨hc, hx⟩) (congrArg Nat.succ hl)

theorem Ucn.last (h : Ucn B 1 u) (hc : HexadecimalDigit c) : Concat B UniversalCharacterName (u ++ [c]) :=
  h [c] (by simp [hc]) rfl

theorem escape_last : Concat B (· = ['\\']) u → SimpleEscapeChar c ∨ OctalDigit c →
    Concat B EscapeSequence (u ++ [c])
  | ⟨s, _, hs, rfl, e⟩, hc =>
    ⟨s, ['\\', c], hs, hc.elim (.simple _ ⟨c, ·, rfl⟩) (.octal _ $ .one c ·), by simp [e]⟩

theorem hexEscape_last : Concat B (· = ['\\', 'x']) u → HexadecimalDigit c → Concat B EscapeSequence (u ++ [c])
  | ⟨s, _, hs, rfl, e⟩, hc => ⟨s, ['\\', 'x', c], hs, .hex _ $ .head c hc, by simp [e]⟩

theorem concat_x : Concat B (· = ['\\']) u → c = 'x' → Concat B (· = ['\\', 'x']) (u ++ [c])
  | ⟨s, _, hs, rfl, e⟩, hc => ⟨s, _, hs, rfl, by simp [e, hc]⟩

/-! ### Identifiers and literals -/

theorem IdPre.snoc {n} : ∀ {s}, IdPre s → IdentifierNondigit n → Identifier (s ++ n)
  | _, .inl rfl => .nondigit n
  | s, .inr h   => .tail_nondigit s n h

theorem CharPre.of_ch0 : Read .ch0 u → CharPre u
  | ⟨p, e⟩ => ⟨p, [], .nil, e⟩

theorem CharPre.of_ch : Read .ch u → CharPre u
  | ⟨p, s, hs, e⟩ => ⟨p, s, ((Plus.iff_star' EscapeSequence.not_nil).mp hs).left, e⟩

theorem CharPre.snoc {s x} : CharPre s → CChar x → Read .ch (s ++ x)
  | ⟨p, t, ht, e⟩, hx =>
    have : t ++ x ≠ [] := fun e => EscapeSequence.not_nil ((List.append_eq_nil_iff.mp e).right ▸ hx)
    ⟨p, t ++ x, (Plus.iff_star' EscapeSequence.not_nil).mpr ⟨ht.snoc hx, this⟩, by simp [e]⟩

theorem StrPre.snoc {s x} : StrPre s → SChar x → StrPre (s ++ x)
  | ⟨p, t, ht, e⟩, hx => ⟨p, t ++ x, ht.snoc hx, by simp [e]⟩

theorem CharPre.close : Read .ch u → Word (u ++ ['\''])
  | ⟨p, s, hs, e⟩ =>
    have : p ++ '\'' :: (s ++ ['\'']) = u ++ ['\''] := by simp [e]
    .inr $ .inr $ .inl $ this ▸ CharacterConstant.mk p s hs

theorem StrPre.close : StrPre u → Word (u ++ ['"'])
  | ⟨p, s, hs, e⟩ =>
    have ⟨o, ho⟩ := Opt.of_word (L := Plus SChar) (w := s) $
      if hn : s = [] then .inr hn else .inl $ (Plus.iff_star' EscapeSequence.not_nil).mpr ⟨hs, hn⟩
    .inr $ .inr $ .inr $ .inl $ by simpa [e, ho] using StringLiteral.mk p o

theorem Read.identifier : ∀ {q : State} {u : List Char}, Read q u → isId q → Identifier u
  | .id, _, h, _ => h
  | .u, _, rfl, _ | .ul, _, .inl rfl, _ | .ul, _, .inr rfl, _ => .nondigit _ $ .inl ⟨_, by decide, rfl⟩
  | .u8, _, rfl, _ => .tail_digit ['u'] '8' (.nondigit _ $ .inl ⟨_, by decide, rfl⟩) (by decide)

theorem Read.ppNumber : ∀ {q : State} {u : List Char}, Read q u → isNum q → PPNumber u
  | .num, _, h, _ => h
  | .numE, _, ⟨s, _, hs, ⟨e, he, rfl⟩, hu⟩, _ => hu ▸ .tail_nondigit s [e] hs (.inl ⟨e, he.nondigit, rfl⟩)

/-! ### One character -/

/-- One branch of a state's `if` chain, and the rest of the chain. -/
theorem Read.ite {p : Prop} [Decidable p] {q : State} {o : Option State} (h : p → Read q (u ++ [c]))
    (h' : o = some r → Read r (u ++ [c])) (e : (if p then some q else o) = some r) : Read r (u ++ [c]) :=
  if hp : p then Option.some.inj ((ite_eq_left hp).symm.trans e) ▸ h hp
  else h' ((ite_eq_right hp).symm.trans e)

theorem Read.idRest (h : Identifier u) : idRest c = some r → Read r (u ++ [c]) :=
  .ite (Or.rec (IdPre.snoc (.inr h) $ .inl ⟨c, ·, rfl⟩) (.tail_digit u c h)) $
  .ite (concat_snoc $ .inr h) nofun

theorem Read.numRest (h : PPNumber u) : numRest c = some r → Read r (u ++ [c]) :=
  .ite (Or.rec (.tail_digit u c h) (· ▸ .tail_dot u h)) $
  .ite (⟨u, [c], h, ⟨c, ·, rfl⟩, rfl⟩) $
  .ite (.tail_nondigit u [c] h $ .inl ⟨c, ·, rfl⟩) $
  .ite (concat_snoc h) nofun

theorem Read.punctuatorStart : punctuatorStart c = some r → Read r ([] ++ [c]) :=
  .ite (fun hc => .punctuator $ by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hc <;> decide) $
  .ite (fun hc => show [c] ∈ eqWords by obtain rfl | rfl | rfl | rfl | rfl := hc <;> decide) $
  .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $
  .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) nofun

/-- **One character keeps what has been read**: the soundness of the automaton. -/
theorem read_step : ∀ {q : State} {u : List Char}, Read q u → step q c = some r → Read r (u ++ [c])
  | .start, _, rfl =>
    .ite (· ▸ rfl) $ .ite (Or.imp (· ▸ rfl) (· ▸ rfl)) $
    .ite (Identifier.nondigit _ $ .inl ⟨c, ·, rfl⟩) $ .ite (PPNumber.digit c) $
    .ite (⟨none, [], .nil, · ▸ rfl⟩) $ .ite (⟨none, · ▸ rfl⟩) $
    .ite (concat_snoc $ .inl rfl) $ .ite (· ▸ rfl) .punctuatorStart
  | .id, _, h => .idRest h
  | .u, _, rfl =>
    .ite (· ▸ rfl) $ .ite (⟨some ⟨_, .u⟩, [], .nil, · ▸ rfl⟩) $
    .ite (⟨some ⟨'u', .inr $ .inl rfl⟩, · ▸ rfl⟩) $ .idRest $ Read.identifier (q := .u) rfl rfl
  | .u8, _, rfl =>
    .ite (⟨some ⟨_, .u8⟩, [], .nil, · ▸ rfl⟩) $ .idRest $ Read.identifier (q := .u8) rfl rfl
  | .ul, _, .inl rfl =>
    .ite (⟨some ⟨_, .U⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'U', .inr $ .inr rfl⟩, · ▸ rfl⟩) $
    .idRest $ Read.identifier (q := .ul) (.inl rfl) rfl
  | .ul, _, .inr rfl =>
    .ite (⟨some ⟨_, .L⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'L', .inl rfl⟩, · ▸ rfl⟩) $
    .idRest $ Read.identifier (q := .ul) (.inr rfl) rfl
  | .num, _, h => .numRest h
  | .numE, _, h@⟨s, _, hs, ⟨e, he, rfl⟩, hu⟩ =>
    .ite (fun hc => show PPNumber (_ ++ [c]) by simpa [hu] using PPNumber.tail_sign s e c hs he hc) $
    .numRest $ Read.ppNumber (q := .numE) h rfl
  | .idB, _, h | .numB, _, h => .ite (· ▸ Ucn.open4 h) $ .ite (· ▸ Ucn.open8 h) nofun
  | .ch0, _, h =>
    .ite (CharPre.snoc (.of_ch0 h) $ .inl ⟨c, ·, rfl⟩) $ .ite (concat_snoc $ .of_ch0 h) nofun
  | .ch, _, h =>
    .ite (CharPre.snoc (.of_ch h) $ .inl ⟨c, ·, rfl⟩) $ .ite (concat_snoc $ .of_ch h) $
    .ite (· ▸ CharPre.close h) nofun
  | .str, _, h =>
    .ite (StrPre.snoc h $ .inl ⟨c, ·, rfl⟩) $ .ite (concat_snoc h) $ .ite (· ▸ StrPre.close h) nofun
  | .chB, _, h =>
    .ite (of_concat (CharPre.snoc · $ .inr ·) ∘ escape_last h) $ .ite (concat_x h) $
    .ite (· ▸ Ucn.open4 h) $ .ite (· ▸ Ucn.open8 h) nofun
  | .strB, _, h =>
    .ite (of_concat (StrPre.snoc · $ .inr ·) ∘ escape_last h) $ .ite (concat_x h) $
    .ite (· ▸ Ucn.open4 h) $ .ite (· ▸ Ucn.open8 h) nofun
  | .chX,   _, h => .ite (of_concat (CharPre.snoc · $ .inr ·) ∘ hexEscape_last h) nofun
  | .strX,  _, h => .ite (of_concat (StrPre.snoc · $ .inr ·) ∘ hexEscape_last h) nofun
  | .idU1,  _, h => .ite (of_concat (IdPre.snoc · $ .inr ·) ∘ Ucn.last h) nofun
  | .numU1, _, h => .ite (of_concat (PPNumber.tail_nondigit _ _ · $ .inr ·) ∘ Ucn.last h) nofun
  | .chU1,  _, h => .ite (of_concat (CharPre.snoc · $ .inr $ .ucn _ ·) ∘ Ucn.last h) nofun
  | .strU1, _, h => .ite (of_concat (StrPre.snoc · $ .inr $ .ucn _ ·) ∘ Ucn.last h) nofun
  | .idU2,  _, h | .idU3,  _, h | .idU4,  _, h | .idU5,  _, h | .idU6,  _, h | .idU7,  _, h | .idU8,  _, h
  | .numU2, _, h | .numU3, _, h | .numU4, _, h | .numU5, _, h | .numU6, _, h | .numU7, _, h | .numU8, _, h
  | .chU2,  _, h | .chU3,  _, h | .chU4,  _, h | .chU5,  _, h | .chU6,  _, h | .chU7,  _, h | .chU8,  _, h
  | .strU2, _, h | .strU3, _, h | .strU4, _, h | .strU5, _, h | .strU6, _, h | .strU7, _, h | .strU8, _, h =>
    .ite (Ucn.snoc h) nofun
  | .done, _, _ => nofun
  | .eqOnly, u, h =>
    .ite (Word.snoc · $ (show ∀ w ∈ eqWords, w ++ ['='] ∈ punctuatorWords by decide) u h) nofun
  | .dot,  _, rfl => .ite (PPNumber.dot_digit c) $ .ite (congrArg (['.', ·])) nofun
  | .pct,  _, rfl => .ite (Or.rec (Word.snoc ·) (Word.snoc ·)) $ .ite (congrArg (['%', ·])) nofun
  | .pctC, _, rfl => .ite (congrArg (['%', ':', ·])) nofun
  | .lt,   _, rfl =>
    .ite (mem_snoc (ws := eqWords) ·) $ .ite (Or.rec (Word.snoc ·) $ Or.rec (Word.snoc ·) (Word.snoc ·)) nofun
  | .gt,   _, rfl => .ite (mem_snoc (ws := eqWords) ·) $ .ite (Word.snoc ·) nofun
  | .minus, _, rfl => .ite (Or.rec (Word.snoc ·) $ Or.rec (Word.snoc ·) (Word.snoc ·)) nofun
  | .plus,  _, rfl | .amp, _, rfl | .pipe, _, rfl => .ite (Or.rec (Word.snoc ·) (Word.snoc ·)) nofun
  | .dot2,  _, rfl | .pctCP, _, rfl | .hash, _, rfl | .colon, _, rfl => .ite (Word.snoc ·) nofun

theorem Read.word : ∀ {q : State} {u : List Char}, Read q u → accept q → Word u
  | .id,  _, h, _ | .u, _, h, _ | .u8, _, h, _ | .ul, _, h, _ => .inl $ h.identifier rfl
  | .num, _, h, _ | .numE, _, h, _ => .inr $ .inl $ h.ppNumber rfl
  | .done, _, h, _ => h
  | .eqOnly, u, h, _ => .punctuator $ (show ∀ w ∈ eqWords, w ∈ punctuatorWords by decide) u h
  | .dot,  _, rfl, _ | .minus, _, rfl, _ | .plus, _, rfl, _ | .amp, _, rfl, _ | .pipe, _, rfl, _
  | .pct,  _, rfl, _ | .pctC,  _, rfl, _ | .lt,   _, rfl, _ | .gt,  _, rfl, _ | .hash, _, rfl, _
  | .colon, _, rfl, _ => .punctuator $ by decide

end

/-! ## Every word is read -/

section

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

theorem reads_word : Word w → automaton.Lang .start w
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

/-- **The automaton reads the preprocessing tokens of §6.4p1**, header names and single other
characters aside. -/
public
theorem lang_iff : automaton.Lang .start w ↔ Word w where
  mp h :=
    let ⟨_, e, ha⟩ := (Option.any_eq_true ..).mp h
    Read.word (automaton.invariant (P := Read) (q := .start) (u := []) read_step rfl e) ha
  mpr := reads_word

/-- The longest `Word` at `s`, by the automaton. -/
public
theorem run {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) : Run Word s n (automaton.runPlus .start s n) :=
  have : automaton.Lang .start = Word := funext fun _ => propext lang_iff
  this ▸ automaton.run_plus (q := .start) Bool.false_ne_true s n

end

end Token
