module

public import C17.Impl.Automaton
public import C17.Impl.PPTokenBase
public import C17.Impl.CharactersLexer
public import C17.Theory.PreprocessingToken

/-! # One automaton for preprocessing tokens (6.4)

Every kind but header names and the last (`Word`), read together: no character is read again
because one kind did not match. The automaton reads exactly those words (`lang_iff`): each state
says what it has read (`Read`), which each character keeps (`read_step`), and every word leads to
a state that accepts (`steps_word`). -/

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

/-- After the first character of a punctuator, other than `.`. -/
@[expose, inline]
public
def punctuatorStart (c : Char) : Option State :=
  if c = '(' ∨ c = ')' ∨ c = ';' ∨ c = ',' ∨ c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = '~' ∨
      c = '?' then some .done
  else if c = '=' ∨ c = '*' ∨ c = '/' ∨ c = '!' ∨ c = '^' then some .eqOnly
  else if c = '-' then some .minus else if c = '+' then some .plus else if c = '&' then some .amp
  else if c = '|' then some .pipe else if c = '<' then some .lt else if c = '>' then some .gt
  else if c = '#' then some .hash else if c = ':' then some .colon else if c = '%' then some .pct
  else none

/-- After the first character of an identifier. -/
@[expose, inline]
public
def idRest (c : Char) : Option State :=
  if Nondigit c ∨ Digit c then some .id else if c = '\\' then some .idB else none

/-- After the first digit of a pp-number. -/
@[expose, inline]
public
def numRest (c : Char) : Option State :=
  if Digit c ∨ c = '.' then some .num else if ExponentChar c then some .numE
  else if Nondigit c then some .num else if c = '\\' then some .numB else none

/-- After a backslash in quotes: back to `q`, or on to a hexadecimal escape sequence or a universal
character name. -/
@[expose, inline]
public
def escape (q x u₄ U₈ : State) (c : Char) : Option State :=
  if SimpleEscapeChar c ∨ OctalDigit c then some q else if c = 'x' then some x
  else if c = 'u' then some u₄ else if c = 'U' then some U₈ else none

/-- After a backslash out of quotes: on to a universal character name. -/
@[expose, inline]
public
def ucn (u₄ U₈ : State) (c : Char) : Option State :=
  if c = 'u' then some u₄ else if c = 'U' then some U₈ else none

/-- One hexadecimal digit. -/
@[expose, inline]
public
def hex (q : State) (c : Char) : Option State := if HexadecimalDigit c then some q else none

/-- One character. -/
@[expose, inline]
public
def step (q : State) (c : Char) : Option State := match q with
  | .start => if c = 'u' then some .u else if c = 'U' ∨ c = 'L' then some .ul
    else if Nondigit c then some .id else if Digit c then some .num
    else if c = '"' then some .str else if c = '\'' then some .ch0
    else if c = '\\' then some .idB else if c = '.' then some .dot else punctuatorStart c
  | .id => idRest c
  | .u => if c = '8' then some .u8 else if c = '"' then some .str
    else if c = '\'' then some .ch0 else idRest c
  | .u8 => if c = '"' then some .str else idRest c
  | .ul => if c = '"' then some .str else if c = '\'' then some .ch0 else idRest c
  | .idB => ucn .idU4 .idU8 c
  | .num => numRest c
  | .numE => if Sign c then some .num else numRest c
  | .numB => ucn .numU4 .numU8 c
  | .ch0 => if CPlain c then some .ch else if c = '\\' then some .chB else none
  | .ch => if CPlain c then some .ch else if c = '\\' then some .chB
    else if c = '\'' then some .done else none
  | .chB => escape .ch .chX .chU4 .chU8 c
  | .chX => hex .ch c
  | .str => if SPlain c then some .str else if c = '\\' then some .strB
    else if c = '"' then some .done else none
  | .strB => escape .str .strX .strU4 .strU8 c
  | .strX => hex .str c
  | .idU1 => hex .id c
  | .idU2 => hex .idU1 c
  | .idU3 => hex .idU2 c
  | .idU4 => hex .idU3 c
  | .idU5 => hex .idU4 c
  | .idU6 => hex .idU5 c
  | .idU7 => hex .idU6 c
  | .idU8 => hex .idU7 c
  | .numU1 => hex .num c
  | .numU2 => hex .numU1 c
  | .numU3 => hex .numU2 c
  | .numU4 => hex .numU3 c
  | .numU5 => hex .numU4 c
  | .numU6 => hex .numU5 c
  | .numU7 => hex .numU6 c
  | .numU8 => hex .numU7 c
  | .chU1 => hex .ch c
  | .chU2 => hex .chU1 c
  | .chU3 => hex .chU2 c
  | .chU4 => hex .chU3 c
  | .chU5 => hex .chU4 c
  | .chU6 => hex .chU5 c
  | .chU7 => hex .chU6 c
  | .chU8 => hex .chU7 c
  | .strU1 => hex .str c
  | .strU2 => hex .strU1 c
  | .strU3 => hex .strU2 c
  | .strU4 => hex .strU3 c
  | .strU5 => hex .strU4 c
  | .strU6 => hex .strU5 c
  | .strU7 => hex .strU6 c
  | .strU8 => hex .strU7 c
  | .done => none
  | .eqOnly => if c = '=' then some .done else none
  | .dot => if Digit c then some .num else if c = '.' then some .dot2 else none
  | .dot2 => if c = '.' then some .done else none
  | .minus => if c = '>' ∨ c = '-' ∨ c = '=' then some .done else none
  | .plus => if c = '+' ∨ c = '=' then some .done else none
  | .amp => if c = '&' ∨ c = '=' then some .done else none
  | .pipe => if c = '|' ∨ c = '=' then some .done else none
  | .pct => if c = '=' ∨ c = '>' then some .done else if c = ':' then some .pctC else none
  | .pctC => if c = '%' then some .pctCP else none
  | .pctCP => if c = ':' then some .done else none
  | .lt => if c = '<' then some .eqOnly
    else if c = '=' ∨ c = ':' ∨ c = '%' then some .done else none
  | .gt => if c = '>' then some .eqOnly else if c = '=' then some .done else none
  | .hash => if c = '#' then some .done else none
  | .colon => if c = '>' then some .done else none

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
def automaton : Automaton State Char where
  step
  accept
  final
  final_ok {q} h _ := match q, h with | .done, _ => rfl

/-! ## What each state has read -/

/-- Every kind but header names and the last. Identifiers, character constants and string literals
can start alike, as can pp-numbers and punctuators; no two kinds from different groups can. -/
public
abbrev Word (w : List Char) : Prop :=
  (Identifier w ∨ CharacterConstant w ∨ StringLiteral w) ∨ (PPNumber w ∨ Punctuator w)

theorem Word.punctuator {w} (h : w ∈ punctuatorWords) : Word w :=
  .inr $ .inr $ Punctuator.iff_mem.mpr h

/-- `B`, then `x`. -/
def Then (B : List Char → Prop) (x u : List Char) : Prop := ∃ s, B s ∧ u = s ++ x

/-- `B`, then a universal character name that lacks its last `i` hexadecimal digits. -/
def Ucn (B : List Char → Prop) (i : Nat) (u : List Char) : Prop :=
  ∀ h, (∀ y ∈ h, HexadecimalDigit y) → h.length = i → Concat B UniversalCharacterName (u ++ h)

theorem HexQuad.of_length : ∀ {h}, (∀ y ∈ h, HexadecimalDigit y) → h.length = 4 → HexQuad h
  | [a, b, c, d], hh, _ =>
    .mk a b c d (hh a $ by simp) (hh b $ by simp) (hh c $ by simp) (hh d $ by simp)

namespace Ucn

variable {B : List Char → Prop} {u : List Char} {i : Nat} {c : Char}

theorem u4 : Then B ['\\'] u → Ucn B 4 (u ++ ['u'])
  | ⟨s, hs, e⟩, h, hh, hl => ⟨s, _, hs, .u h (HexQuad.of_length hh hl), by simp [e]⟩

theorem U8 : Then B ['\\'] u → Ucn B 8 (u ++ ['U'])
  | ⟨s, hs, e⟩, h, hh, hl => ⟨s, _, hs,
    .U (h.take 4) (h.drop 4)
      (HexQuad.of_length (fun _ => hh _ ∘ List.mem_of_mem_take) (by simp [hl]))
      (HexQuad.of_length (fun _ => hh _ ∘ List.mem_of_mem_drop) (by simp [hl])),
    by simp [e]⟩

theorem snoc (h : Ucn B (i + 1) u) (hc : HexadecimalDigit c) : Ucn B i (u ++ [c]) :=
  fun x hx hl => List.append_cons u c x ▸
    h (c :: x) (List.forall_mem_cons.mpr ⟨hc, hx⟩) (congrArg (· + 1) hl)

theorem last (h : Ucn B 1 u) (hc : HexadecimalDigit c) :
    Concat B UniversalCharacterName (u ++ [c]) :=
  h [c] (fun _ hy => List.mem_singleton.mp hy ▸ hc) rfl

end Ucn

/-- Nothing, or an identifier. -/
def IdPre (s : List Char) : Prop := s = [] ∨ Identifier s

theorem IdPre.snoc {n} : ∀ {s}, IdPre s → IdentifierNondigit n → Identifier (s ++ n)
  | _, .inl rfl => .nondigit n
  | s, .inr h => .tail_nondigit s n h

/-- An opened character constant, up to the end of a *c-char*. -/
def CharPre (u : List Char) : Prop :=
  ∃ (p : Opt CharPrefix) (s : List Char), Star CChar s ∧ u = p ++ '\'' :: s

/-- An opened string literal, up to the end of an *s-char*. -/
def StrPre (u : List Char) : Prop :=
  ∃ (p : Opt EncodingPrefix) (s : List Char), Star SChar s ∧ u = p ++ '"' :: s

/-- The punctuators that only `=` can lengthen. -/
def eqWords : List (List Char) := [['='], ['*'], ['/'], ['!'], ['^'], ['<', '<'], ['>', '>']]

/-- What has been read at each state. -/
def Read : State → List Char → Prop
  | .start => (· = [])
  | .id => Identifier
  | .u => (· = ['u'])
  | .u8 => (· = ['u', '8'])
  | .ul => fun u => u = ['U'] ∨ u = ['L']
  | .idB => Then IdPre ['\\']
  | .num => PPNumber
  | .numE => fun u => ∃ e, ExponentChar e ∧ Then PPNumber [e] u
  | .numB => Then PPNumber ['\\']
  | .ch0 => fun u => ∃ p : Opt CharPrefix, u = p ++ ['\'']
  | .ch => fun u => ∃ (p : Opt CharPrefix) (s : List Char), Plus CChar s ∧ u = p ++ '\'' :: s
  | .chB => Then CharPre ['\\']
  | .chX => Then CharPre ['\\', 'x']
  | .str => StrPre
  | .strB => Then StrPre ['\\']
  | .strX => Then StrPre ['\\', 'x']
  | .idU1 => Ucn IdPre 1
  | .idU2 => Ucn IdPre 2
  | .idU3 => Ucn IdPre 3
  | .idU4 => Ucn IdPre 4
  | .idU5 => Ucn IdPre 5
  | .idU6 => Ucn IdPre 6
  | .idU7 => Ucn IdPre 7
  | .idU8 => Ucn IdPre 8
  | .numU1 => Ucn PPNumber 1
  | .numU2 => Ucn PPNumber 2
  | .numU3 => Ucn PPNumber 3
  | .numU4 => Ucn PPNumber 4
  | .numU5 => Ucn PPNumber 5
  | .numU6 => Ucn PPNumber 6
  | .numU7 => Ucn PPNumber 7
  | .numU8 => Ucn PPNumber 8
  | .chU1 => Ucn CharPre 1
  | .chU2 => Ucn CharPre 2
  | .chU3 => Ucn CharPre 3
  | .chU4 => Ucn CharPre 4
  | .chU5 => Ucn CharPre 5
  | .chU6 => Ucn CharPre 6
  | .chU7 => Ucn CharPre 7
  | .chU8 => Ucn CharPre 8
  | .strU1 => Ucn StrPre 1
  | .strU2 => Ucn StrPre 2
  | .strU3 => Ucn StrPre 3
  | .strU4 => Ucn StrPre 4
  | .strU5 => Ucn StrPre 5
  | .strU6 => Ucn StrPre 6
  | .strU7 => Ucn StrPre 7
  | .strU8 => Ucn StrPre 8
  | .done => Word
  | .eqOnly => (· ∈ eqWords)
  | .dot => (· = ['.'])
  | .dot2 => (· = ['.', '.'])
  | .minus => (· = ['-'])
  | .plus => (· = ['+'])
  | .amp => (· = ['&'])
  | .pipe => (· = ['|'])
  | .pct => (· = ['%'])
  | .pctC => (· = ['%', ':'])
  | .pctCP => (· = ['%', ':', '%'])
  | .lt => (· = ['<'])
  | .gt => (· = ['>'])
  | .hash => (· = ['#'])
  | .colon => (· = [':'])

section

variable {u : List Char} {c : Char} {r : State}

/-- A word that ends in a character known to be `d`. -/
theorem mem_snoc {ws : List (List Char)} {d : Char} (hc : c = d)
    (h : u ++ [d] ∈ ws := by decide) : u ++ [c] ∈ ws :=
  hc ▸ h

theorem Word.snoc {d : Char} (hc : c = d) (h : u ++ [d] ∈ punctuatorWords := by decide) :
    Word (u ++ [c]) :=
  .punctuator $ mem_snoc hc h

/-- One branch of a state's `if` chain, and the rest of the chain. -/
theorem Read.ite {p : Prop} [Decidable p] {q : State} {o : Option State}
    (h : p → Read q (u ++ [c])) (h' : o = some r → Read r (u ++ [c]))
    (e : (if p then some q else o) = some r) : Read r (u ++ [c]) :=
  if hp : p then Option.some.inj ((ite_eq_left hp).symm.trans e) ▸ h hp
  else h' ((ite_eq_right hp).symm.trans e)

theorem Read.idRest (h : Identifier u) : idRest c = some r → Read r (u ++ [c]) :=
  .ite (·.elim (IdPre.snoc (.inr h) $ .inl ⟨c, ·, rfl⟩) (.tail_digit u c h)) $
  .ite (⟨u, .inr h, · ▸ rfl⟩) nofun

theorem Read.numRest (h : PPNumber u) : numRest c = some r → Read r (u ++ [c]) :=
  .ite (·.elim (.tail_digit u c h) (· ▸ .tail_dot u h)) $
  .ite (⟨c, ·, u, h, rfl⟩) $
  .ite (.tail_nondigit u [c] h $ .inl ⟨c, ·, rfl⟩) $
  .ite (⟨u, h, · ▸ rfl⟩) nofun

theorem Read.escape {B : List Char → Prop} {q x u₄ U₈ : State} (h : Then B ['\\'] u)
    (hq : ∀ {s x}, B s → EscapeSequence x → Read q (s ++ x))
    (hx : Then B ['\\', 'x'] (u ++ [c]) → Read x (u ++ [c]))
    (h₄ : Ucn B 4 (u ++ [c]) → Read u₄ (u ++ [c])) (h₈ : Ucn B 8 (u ++ [c]) → Read U₈ (u ++ [c])) :
    escape q x u₄ U₈ c = some r → Read r (u ++ [c]) :=
  let ⟨s, hs, e⟩ := h
  have e : s ++ ['\\', c] = u ++ [c] := by simp [e]
  .ite (e ▸ hq hs $ ·.elim (.simple _ ⟨c, ·, rfl⟩) (.octal _ $ .one c ·)) $
  .ite (fun hc => hx ⟨s, hs, e.symm.trans (hc ▸ rfl)⟩) $
  .ite (fun hc => h₄ $ hc ▸ .u4 h) $
  .ite (fun hc => h₈ $ hc ▸ .U8 h) nofun

/-- A hexadecimal escape sequence, once it has a digit. -/
theorem hexEscape {B : List Char → Prop} {P : List Char → Prop} (h : Then B ['\\', 'x'] u)
    (hP : ∀ {s x}, B s → EscapeSequence x → P (s ++ x)) (hc : HexadecimalDigit c) : P (u ++ [c]) :=
  let ⟨s, hs, e⟩ := h
  (by simp [e] : s ++ ['\\', 'x', c] = u ++ [c]) ▸ hP hs (.hex _ $ .head c hc)

/-- A universal character name, once it has its digits. -/
theorem ucnEscape {B : List Char → Prop} {P : List Char → Prop} (h : Ucn B 1 u)
    (hP : ∀ {s x}, B s → UniversalCharacterName x → P (s ++ x)) (hc : HexadecimalDigit c) :
    P (u ++ [c]) :=
  let ⟨_, _, hs, hx, e⟩ := h.last hc
  e ▸ hP hs hx

/-- One more *c-char*. -/
theorem CharPre.snoc {s x} : CharPre s → CChar x → Read .ch (s ++ x)
  | ⟨p, t, ht, e⟩, hx => ⟨p, t ++ x, (Plus.iff_star' EscapeSequence.not_nil).mpr
      ⟨ht.snoc hx, fun e => EscapeSequence.not_nil ((List.append_eq_nil_iff.mp e).2 ▸ hx)⟩,
    by simp [e]⟩

theorem CharPre.of_ch0 : Read .ch0 u → CharPre u
  | ⟨p, e⟩ => ⟨p, [], .nil, e⟩

theorem CharPre.of_ch : Read .ch u → CharPre u
  | ⟨p, s, hs, e⟩ => ⟨p, s, ((Plus.iff_star' EscapeSequence.not_nil).mp hs).1, e⟩

/-- One more *s-char*. -/
theorem StrPre.snoc {s x} : StrPre s → SChar x → StrPre (s ++ x)
  | ⟨p, t, ht, e⟩, hx => ⟨p, t ++ x, ht.snoc hx, by simp [e]⟩

theorem CharPre.close : Read .ch u → Word (u ++ ['\''])
  | ⟨p, s, hs, e⟩ => .inl $ .inr $ .inl $ Eq.subst (motive := CharacterConstant)
    (by simp [e] : ↑p ++ '\'' :: (s ++ ['\'']) = u ++ ['\'']) (.mk p s hs)

theorem StrPre.close : StrPre u → Word (u ++ ['"'])
  | ⟨p, s, hs, e⟩ =>
    have ⟨o, ho⟩ := Opt.of_word (L := Plus SChar) (w := s) $ if hn : s = [] then .inr hn
      else .inl $ (Plus.iff_star' EscapeSequence.not_nil).mpr ⟨hs, hn⟩
    .inl $ .inr $ .inr $ by simpa [e, ho] using StringLiteral.mk p o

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
    .ite (⟨[], .inl rfl, · ▸ rfl⟩) $ .ite (· ▸ rfl) .punctuatorStart
  | .id, _, h => .idRest h
  | .u, _, rfl =>
    .ite (· ▸ rfl) $ .ite (⟨some ⟨_, .u⟩, [], .nil, · ▸ rfl⟩) $
    .ite (⟨some ⟨'u', .inr $ .inl rfl⟩, · ▸ rfl⟩) $
    .idRest $ .nondigit _ $ .inl ⟨'u', by decide, rfl⟩
  | .u8, _, rfl =>
    .ite (⟨some ⟨_, .u8⟩, [], .nil, · ▸ rfl⟩) $
    .idRest $ .tail_digit ['u'] '8' (.nondigit _ $ .inl ⟨'u', by decide, rfl⟩) (by decide)
  | .ul, _, .inl rfl =>
    .ite (⟨some ⟨_, .U⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'U', .inr $ .inr rfl⟩, · ▸ rfl⟩) $
    .idRest $ .nondigit _ $ .inl ⟨'U', by decide, rfl⟩
  | .ul, _, .inr rfl =>
    .ite (⟨some ⟨_, .L⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'L', .inl rfl⟩, · ▸ rfl⟩) $
    .idRest $ .nondigit _ $ .inl ⟨'L', by decide, rfl⟩
  | .num, _, h => .numRest h
  | .numE, _, ⟨e, he, s, hs, hu⟩ =>
    .ite (fun hc => by simpa [Read, hu] using PPNumber.tail_sign s e c hs he hc) $
    .numRest $ hu ▸ PPNumber.tail_nondigit s [e] hs (.inl ⟨e, he.nondigit, rfl⟩)
  | .idB, _, h | .numB, _, h => .ite (· ▸ Ucn.u4 h) $ .ite (· ▸ Ucn.U8 h) nofun
  | .ch0, u, h =>
    .ite (CharPre.snoc (.of_ch0 h) $ .inl ⟨c, ·, rfl⟩) $ .ite (⟨u, .of_ch0 h, · ▸ rfl⟩) nofun
  | .ch, u, h =>
    .ite (CharPre.snoc (.of_ch h) $ .inl ⟨c, ·, rfl⟩) $ .ite (⟨u, .of_ch h, · ▸ rfl⟩) $
    .ite (· ▸ CharPre.close h) nofun
  | .str, u, h =>
    .ite (StrPre.snoc h $ .inl ⟨c, ·, rfl⟩) $ .ite (⟨u, h, · ▸ rfl⟩) $
    .ite (· ▸ StrPre.close h) nofun
  | .chB, _, h => .escape h (fun hs hx => CharPre.snoc hs (.inr hx)) id id id
  | .strB, _, h => .escape h (fun hs hx => StrPre.snoc hs (.inr hx)) id id id
  | .chX, _, h => .ite (hexEscape h fun hs hx => CharPre.snoc hs (.inr hx)) nofun
  | .strX, _, h => .ite (hexEscape h fun hs hx => StrPre.snoc hs (.inr hx)) nofun
  | .idU1, _, h => .ite (ucnEscape h fun hs hx => IdPre.snoc hs (.inr hx)) nofun
  | .numU1, _, h => .ite (ucnEscape h fun hs hx => PPNumber.tail_nondigit _ _ hs (.inr hx)) nofun
  | .chU1, _, h => .ite (ucnEscape h fun hs hx => CharPre.snoc hs (.inr (.ucn _ hx))) nofun
  | .strU1, _, h => .ite (ucnEscape h fun hs hx => StrPre.snoc hs (.inr (.ucn _ hx))) nofun
  | .idU2, _, h | .idU3, _, h | .idU4, _, h | .idU5, _, h | .idU6, _, h | .idU7, _, h
  | .idU8, _, h | .numU2, _, h | .numU3, _, h | .numU4, _, h | .numU5, _, h | .numU6, _, h
  | .numU7, _, h | .numU8, _, h | .chU2, _, h | .chU3, _, h | .chU4, _, h | .chU5, _, h
  | .chU6, _, h | .chU7, _, h | .chU8, _, h | .strU2, _, h | .strU3, _, h | .strU4, _, h
  | .strU5, _, h | .strU6, _, h | .strU7, _, h | .strU8, _, h =>
    .ite (Ucn.snoc h) nofun
  | .eqOnly, u, h => .ite (Word.snoc · $
      (by decide : ∀ w ∈ eqWords, w ++ ['='] ∈ punctuatorWords) u h) nofun
  | .dot, _, rfl => .ite (PPNumber.dot_digit c) $ .ite (congrArg (['.', ·])) nofun
  | .minus, _, rfl =>
    .ite (·.elim (Word.snoc ·) (·.elim (Word.snoc ·) (Word.snoc ·))) nofun
  | .plus, _, rfl | .amp, _, rfl | .pipe, _, rfl => .ite (·.elim (Word.snoc ·) (Word.snoc ·)) nofun
  | .pct, _, rfl =>
    .ite (·.elim (Word.snoc ·) (Word.snoc ·)) $ .ite (congrArg (['%', ·])) nofun
  | .pctC, _, rfl => .ite (congrArg (['%', ':', ·])) nofun
  | .lt, _, rfl => .ite (mem_snoc (ws := eqWords) ·) $
    .ite (·.elim (Word.snoc ·) (·.elim (Word.snoc ·) (Word.snoc ·))) nofun
  | .gt, _, rfl => .ite (mem_snoc (ws := eqWords) ·) $ .ite (Word.snoc ·) nofun
  | .dot2, _, rfl | .pctCP, _, rfl | .hash, _, rfl | .colon, _, rfl => .ite (Word.snoc ·) nofun
  | .done, _, _ => nofun

/-- An accepting state has read a word. -/
theorem Read.word : ∀ {q : State} {u : List Char}, Read q u → accept q → Word u
  | .id, _, h, _ => .inl $ .inl h
  | .u, _, rfl, _ => .inl $ .inl $ .nondigit _ $ .inl ⟨'u', by decide, rfl⟩
  | .u8, _, rfl, _ => .inl $ .inl $
    .tail_digit ['u'] '8' (.nondigit _ $ .inl ⟨'u', by decide, rfl⟩) (by decide)
  | .ul, _, .inl rfl, _ => .inl $ .inl $ .nondigit _ $ .inl ⟨'U', by decide, rfl⟩
  | .ul, _, .inr rfl, _ => .inl $ .inl $ .nondigit _ $ .inl ⟨'L', by decide, rfl⟩
  | .num, _, h, _ => .inr $ .inl h
  | .numE, _, ⟨e, he, s, hs, hu⟩, _ =>
    .inr $ .inl $ hu ▸ PPNumber.tail_nondigit s [e] hs (.inl ⟨e, he.nondigit, rfl⟩)
  | .done, _, h, _ => h
  | .eqOnly, u, h, _ => .punctuator $ (by decide : ∀ w ∈ eqWords, w ∈ punctuatorWords) u h
  | .dot, _, rfl, _ | .minus, _, rfl, _ | .plus, _, rfl, _ | .amp, _, rfl, _ | .pipe, _, rfl, _
  | .pct, _, rfl, _ | .pctC, _, rfl, _ | .lt, _, rfl, _ | .gt, _, rfl, _ | .hash, _, rfl, _
  | .colon, _, rfl, _ =>
    .punctuator $ by decide

end

/-! ## Every word is read -/

section

variable {q q' r : State} {c : Char} {w x : List Char} {o : Option State}

theorem steps_cons (h : step q c = some r) (h' : automaton.steps r w = o) :
    automaton.steps q (c :: w) = o :=
  (congrArg (· >>= (automaton.steps · w)) h).trans h'

theorem steps_one (h : step q c = some r) : automaton.steps q [c] = some r := steps_cons h rfl

/-- By a branch that is taken. -/
theorem ite_take {p : Prop} [Decidable p] (hp : p) : (if p then some r else o) = some r :=
  ite_eq_left hp

/-- Past a branch that is not taken. -/
theorem ite_skip {p : Prop} [Decidable p] {o' : Option State} (hp : ¬p) (h : o = some r) :
    (if p then o' else o) = some r :=
  (ite_eq_right hp).trans h

/-- A hexadecimal digit leads from `q` to `r`. -/
abbrev Hex (q r : State) : Prop := ∀ {c}, HexadecimalDigit c → step q c = some r

theorem steps_quad {q₁ q₂ q₃ q₄ : State} (h₄ : Hex q₄ q₃) (h₃ : Hex q₃ q₂) (h₂ : Hex q₂ q₁)
    (h₁ : Hex q₁ q) : ∀ {x}, HexQuad x → automaton.steps q₄ x = some q
  | _, .mk _ _ _ _ ha hb hc hd =>
    steps_cons (h₄ ha) $ steps_cons (h₃ hb) $ steps_cons (h₂ hc) $ steps_one (h₁ hd)

/-- A universal character name leads from `q'` to `q`, by a backslash state and eight more. -/
theorem steps_ucn {b q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ : State} (hb : step q' '\\' = some b)
    (hu : step b 'u' = some q₄) (hU : step b 'U' = some q₈) (h₈ : Hex q₈ q₇) (h₇ : Hex q₇ q₆)
    (h₆ : Hex q₆ q₅) (h₅ : Hex q₅ q₄) (h₄ : Hex q₄ q₃) (h₃ : Hex q₃ q₂) (h₂ : Hex q₂ q₁)
    (h₁ : Hex q₁ q) : ∀ {x}, UniversalCharacterName x → automaton.steps q' x = some q
  | _, .u _ h => steps_cons hb $ steps_cons hu $ steps_quad h₄ h₃ h₂ h₁ h
  | _, .U _ _ h h' => steps_cons hb $ steps_cons hU $
    automaton.steps_trans (steps_quad h₈ h₇ h₆ h₅ h) (steps_quad h₄ h₃ h₂ h₁ h')

theorem steps_ucn_id (hb : step q '\\' = some .idB) :
    UniversalCharacterName x → automaton.steps q x = some .id :=
  steps_ucn (q₄ := .idU4) (q₈ := .idU8) hb rfl rfl ite_take ite_take ite_take ite_take
    ite_take ite_take ite_take ite_take

theorem steps_ucn_num (hb : step q '\\' = some .numB) :
    UniversalCharacterName x → automaton.steps q x = some .num :=
  steps_ucn (q₄ := .numU4) (q₈ := .numU8) hb rfl rfl ite_take ite_take ite_take ite_take
    ite_take ite_take ite_take ite_take

theorem steps_hexEscape {b x' : State} (hb : step q' '\\' = some b) (hx : step b 'x' = some x')
    (hd : Hex x' q) (hq : Hex q q) :
    ∀ {x}, HexadecimalEscapeSequence x → automaton.steps q' x = some q
  | _, .head _ h => steps_cons hb $ steps_cons hx $ steps_one $ hd h
  | _, .tail _ _ h h' => automaton.steps_trans (steps_hexEscape hb hx hd hq h) $ steps_one $ hq h'

/-- An escape sequence leads from `q'` to `q`, where a hexadecimal digit stays. -/
theorem steps_escape {b x' : State} (hb : step q' '\\' = some b)
    (ho : ∀ {c}, SimpleEscapeChar c ∨ OctalDigit c → step b c = some q)
    (hx : step b 'x' = some x') (hd : Hex x' q) (hq : Hex q q)
    (hu : ∀ {x}, UniversalCharacterName x → automaton.steps q' x = some q) :
    ∀ {x}, EscapeSequence x → automaton.steps q' x = some q
  | _, .simple _ ⟨_, h, e⟩ => e ▸ steps_cons hb $ steps_one $ ho $ .inl h
  | _, .octal _ (.one _ h) => steps_cons hb $ steps_one $ ho $ .inr h
  | _, .octal _ (.two _ _ h h₁) =>
    steps_cons hb $ steps_cons (ho $ .inr h) $ steps_one $ hq h₁.hexadecimal
  | _, .octal _ (.three _ _ _ h h₁ h₂) => steps_cons hb $ steps_cons (ho $ .inr h) $
    steps_cons (hq h₁.hexadecimal) $ steps_one $ hq h₂.hexadecimal
  | _, .hex _ h => steps_hexEscape hb hx hd hq h
  | _, .ucn _ h => hu h

/-- `w` leads from the start to a state of `P`. -/
def Reads (P : State → Prop) (w : List Char) : Prop := ∃ r, automaton.steps .start w = some r ∧ P r

theorem Reads.append {P P' : State → Prop} {v} (h : Reads P w)
    (h' : ∀ {q}, P q → ∃ r, automaton.steps q v = some r ∧ P' r) : Reads P' (w ++ v) :=
  let ⟨_, hw, hq⟩ := h
  let ⟨r, hv, hr⟩ := h' hq
  ⟨r, automaton.steps_trans hw hv, hr⟩

/-- The states of an identifier. -/
def InId (q : State) : Prop := q = .id ∨ q = .u ∨ q = .u8 ∨ q = .ul

theorem InId.backslash : ∀ {q}, InId q → step q '\\' = some .idB
  | _, .inl rfl | _, .inr (.inl rfl) | _, .inr (.inr (.inl rfl)) | _, .inr (.inr (.inr rfl)) => rfl

theorem ne_of_idChar {d : Char} (hc : Nondigit c ∨ Digit c)
    (hd : ¬(Nondigit d ∨ Digit d) := by decide) : c ≠ d :=
  fun e => hd (e ▸ hc)

theorem InId.char : ∀ {q}, InId q → Nondigit c ∨ Digit c →
    ∃ r, automaton.steps q [c] = some r ∧ InId r
  | _, .inl rfl, hc => ⟨.id, steps_one $ ite_take hc, .inl rfl⟩
  | _, .inr (.inl rfl), hc =>
    if h : c = '8' then ⟨.u8, steps_one $ ite_take h, .inr $ .inr $ .inl rfl⟩
    else ⟨.id, steps_one $ ite_skip h $ ite_skip (ne_of_idChar hc) $ ite_skip (ne_of_idChar hc) $
      ite_take hc, .inl rfl⟩
  | _, .inr (.inr (.inl rfl)), hc =>
    ⟨.id, steps_one $ ite_skip (ne_of_idChar hc) $ ite_take hc, .inl rfl⟩
  | _, .inr (.inr (.inr rfl)), hc =>
    ⟨.id, steps_one $ ite_skip (ne_of_idChar hc) $ ite_skip (ne_of_idChar hc) $ ite_take hc,
      .inl rfl⟩

theorem reads_nondigit (hc : Nondigit c) : Reads InId [c] :=
  if hu : c = 'u' then ⟨.u, steps_one $ ite_take hu, .inr $ .inl rfl⟩
  else if hU : c = 'U' ∨ c = 'L' then
    ⟨.ul, steps_one $ ite_skip hu $ ite_take hU, .inr $ .inr $ .inr rfl⟩
  else ⟨.id, steps_one $ ite_skip hu $ ite_skip hU $ ite_take hc, .inl rfl⟩

theorem reads_identifier : ∀ {w}, Identifier w → Reads InId w
  | _, .nondigit _ (.inl ⟨_, hc, rfl⟩) => reads_nondigit hc
  | _, .nondigit _ (.inr hx) => ⟨.id, steps_ucn_id rfl hx, .inl rfl⟩
  | _, .tail_nondigit _ _ h (.inl ⟨_, hc, rfl⟩) => (reads_identifier h).append (·.char $ .inl hc)
  | _, .tail_nondigit _ _ h (.inr hx) =>
    (reads_identifier h).append fun hq => ⟨.id, steps_ucn_id hq.backslash hx, .inl rfl⟩
  | _, .tail_digit _ _ h hd => (reads_identifier h).append (·.char $ .inr hd)

/-- The states of a pp-number. -/
def InNum (q : State) : Prop := q = .num ∨ q = .numE

theorem InNum.backslash : ∀ {q}, InNum q → step q '\\' = some .numB
  | _, .inl rfl | _, .inr rfl => rfl

/-- But for a sign, both states of a pp-number go on alike. -/
theorem InNum.step (hc : ¬Sign c) (h : numRest c = some r) : ∀ {q}, InNum q → step q c = some r
  | _, .inl rfl => h
  | _, .inr rfl => ite_skip hc h

/-- No character is in two classes whose ranges are disjoint. -/
theorem apart {p p' : Char → Prop} [CharClass p] [CharClass p'] (hc : p c)
    (h : (CharClass.ranges p).Disjoint (CharClass.ranges p') := by decide +kernel) : ¬p' c :=
  CharSet.Disjoint.elim h (CharClass.mem c hc) ∘ CharClass.mem c

theorem numRest_nondigit (hc : Nondigit c) : ∃ r, numRest c = some r ∧ InNum r :=
  have hd : ¬(Digit c ∨ c = '.') := not_or.mpr ⟨apart hc, CharClass.ne hc⟩
  if he : ExponentChar c then ⟨.numE, ite_skip hd $ ite_take he, .inr rfl⟩
  else ⟨.num, ite_skip hd $ ite_skip he $ ite_take hc, .inl rfl⟩

theorem reads_number : ∀ {w}, PPNumber w → Reads InNum w
  | _, .digit d hd =>
    ⟨.num, steps_one $ ite_skip (CharClass.ne hd) $
      ite_skip (not_or.mpr ⟨CharClass.ne hd, CharClass.ne hd⟩) $ ite_skip (apart hd) $ ite_take hd,
      .inl rfl⟩
  | _, .dot_digit _ hd => ⟨.num, steps_cons rfl $ steps_one $ ite_take hd, .inl rfl⟩
  | _, .tail_digit _ _ h hd => (reads_number h).append fun hq =>
    ⟨.num, steps_one $ hq.step (apart hd) $ ite_take $ .inl hd, .inl rfl⟩
  | _, .tail_nondigit _ _ h (.inl ⟨_, hc, rfl⟩) => (reads_number h).append fun hq =>
    let ⟨r, hr, hr'⟩ := numRest_nondigit hc
    ⟨r, steps_one $ hq.step (apart hc) hr, hr'⟩
  | _, .tail_nondigit _ _ h (.inr hx) =>
    (reads_number h).append fun hq => ⟨.num, steps_ucn_num hq.backslash hx, .inl rfl⟩
  | _, .tail_sign _ e _ h he hc => (reads_number h).append fun hq =>
    have he : ExponentChar e := he
    have hd : ¬(Digit e ∨ e = '.') := not_or.mpr ⟨apart he, CharClass.ne he⟩
    ⟨.num, steps_cons (hq.step (apart he) $ ite_skip hd $ ite_take he) $
      steps_one $ ite_take hc, .inl rfl⟩
  | _, .tail_dot _ h => (reads_number h).append fun hq =>
    ⟨.num, steps_one $ hq.step (by decide) $ ite_take $ .inr rfl, .inl rfl⟩

theorem steps_cChar : ∀ {q}, q = .ch0 ∨ q = .ch → CChar x → automaton.steps q x = some .ch
  | _, .inl rfl, .inl ⟨_, hc, e⟩ | _, .inr rfl, .inl ⟨_, hc, e⟩ =>
    e ▸ steps_one (ite_take $ show CPlain _ from hc)
  | _, .inl rfl, .inr hx | _, .inr rfl, .inr hx =>
    steps_escape (q := .ch) rfl ite_take rfl ite_take (ite_take ·.cPlain)
      (steps_ucn (q₄ := .chU4) (q₈ := .chU8) rfl rfl rfl ite_take ite_take ite_take ite_take
        ite_take ite_take ite_take ite_take) hx

theorem steps_sChar : SChar x → automaton.steps .str x = some .str
  | .inl ⟨_, hc, e⟩ => e ▸ steps_one (ite_take $ show SPlain _ from hc)
  | .inr hx =>
    steps_escape (q := .str) rfl ite_take rfl ite_take (ite_take ·.sPlain)
      (steps_ucn (q₄ := .strU4) (q₈ := .strU8) rfl rfl rfl ite_take ite_take ite_take ite_take
        ite_take ite_take ite_take ite_take) hx

theorem steps_cChars : ∀ {s}, Plus CChar s → automaton.steps .ch0 s = some .ch
  | _, .single _ h => steps_cChar (.inl rfl) h
  | _, .tail _ _ h h' => automaton.steps_trans (steps_cChars h) $ steps_cChar (.inr rfl) h'

theorem steps_sChars : ∀ {s}, Plus SChar s → automaton.steps .str s = some .str
  | _, .single _ h => steps_sChar h
  | _, .tail _ _ h h' => automaton.steps_trans (steps_sChars h) $ steps_sChar h'

theorem reads_word : Word w → Reads (accept ·) w
  | .inl (.inl h) =>
    let ⟨r, hr, hq⟩ := reads_identifier h
    ⟨r, hr, match r, hq with
      | _, .inl rfl | _, .inr (.inl rfl) | _, .inr (.inr (.inl rfl))
      | _, .inr (.inr (.inr rfl)) => rfl⟩
  | .inl (.inr (.inl (.mk p s hs))) =>
    have hp : automaton.steps .start (p ++ ['\'']) = some .ch0 := match p with
      | none | some ⟨_, .inl rfl⟩ | some ⟨_, .inr (.inl rfl)⟩ | some ⟨_, .inr (.inr rfl)⟩ => rfl
    ⟨.done, List.append_cons _ '\'' _ ▸ automaton.steps_trans hp
      (automaton.steps_trans (steps_cChars hs) rfl), rfl⟩
  | .inl (.inr (.inr (.mk p s))) =>
    have hp : automaton.steps .start (p ++ ['"']) = some .str := match p with
      | none | some ⟨_, .u8⟩ | some ⟨_, .u⟩ | some ⟨_, .U⟩ | some ⟨_, .L⟩ => rfl
    have hs : automaton.steps .str s = some .str := match s with
      | none => rfl
      | some ⟨_, hs⟩ => steps_sChars hs
    ⟨.done, List.append_cons _ '"' _ ▸ automaton.steps_trans hp (automaton.steps_trans hs rfl), rfl⟩
  | .inr (.inl h) =>
    let ⟨r, hr, hq⟩ := reads_number h
    ⟨r, hr, match r, hq with | _, .inl rfl | _, .inr rfl => rfl⟩
  | .inr (.inr h) => (Option.any_eq_true ..).mp $
    (by decide +kernel : ∀ w ∈ punctuatorWords, (automaton.steps .start w).any accept) w $
      Punctuator.iff_mem.mp h

/-- **The automaton reads the preprocessing tokens of §6.4p1**, header names and single other
characters aside. -/
public
theorem lang_iff : automaton.Lang .start w ↔ Word w :=
  automaton.lang_iff_steps.trans
    ⟨fun ⟨_, h, ha⟩ =>
      Read.word (automaton.invariant (P := Read) (q := .start) (u := []) read_step rfl h) ha,
      reads_word⟩

end

end Token
