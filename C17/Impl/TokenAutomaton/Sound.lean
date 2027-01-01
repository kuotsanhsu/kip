module

public import C17.Impl.TokenAutomaton
import C17.Impl.Automaton.Words
import C17.Impl.CharactersLexer
public import C17.Theory.PreprocessingToken
import C17.Theory.Grammar

/-! # What the automaton of preprocessing tokens reads is a word

Each state says what it has read (`Read`), and each character keeps that (`read_step`). -/

namespace Token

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
  | .str    => StrPre
  | .strB   => Concat StrPre (· = ['\\'])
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

variable {B L P : List Char → Prop} {u : List Char} {c d : Char}

theorem Word.punctuator (h : u ∈ punctuatorWords) : Word u := .inr $ .inr $ .inr $ .inr $ Punctuator.iff_mem.mpr h

theorem mem_snoc {ws : List (List Char)} (hc : c = d) (h : u ++ [d] ∈ ws := by decide +kernel) : u ++ [c] ∈ ws :=
  hc ▸ h

theorem Word.snoc (hc : c = d) (h : u ++ [d] ∈ punctuatorWords := by decide +kernel) : Word (u ++ [c]) :=
  .punctuator $ mem_snoc hc h

theorem concat_snoc (h : B u) (hc : c = d) : Concat B (· = [d]) (u ++ [c]) := ⟨u, [c], h, hc ▸ rfl, rfl⟩

theorem of_concat (hP : ∀ {s x}, B s → L x → P (s ++ x)) : Concat B L u → P u
  | ⟨_, _, hs, hx, e⟩ => e ▸ hP hs hx

/-! ### Escapes -/

theorem concat_u {v} (hv : ∀ y ∈ v, HexadecimalDigit y) (hl : v.length = 4) :
    Concat B (· = ['\\']) u → Concat B UniversalCharacterName (u ++ ['u'] ++ v)
  | ⟨s, _, hs, rfl, e⟩ => ⟨s, _, hs, .u v (HexQuad.iff.mpr ⟨hv, hl⟩), by simp [e]⟩

theorem concat_U {v} (hv : ∀ y ∈ v, HexadecimalDigit y) (hl : v.length = 8) :
    Concat B (· = ['\\']) u → Concat B UniversalCharacterName (u ++ ['U'] ++ v)
  | ⟨s, _, hs, rfl, e⟩ =>
    have h₁ := HexQuad.iff.mpr ⟨fun _ => hv _ ∘ List.mem_of_mem_take (i := 4), by simp [hl]⟩
    have h₂ := HexQuad.iff.mpr ⟨fun _ => hv _ ∘ List.mem_of_mem_drop (i := 4), by simp [hl]⟩
    ⟨s, _, hs, .U _ _ h₁ h₂, by simp [e]⟩

theorem concat_x : ∀ {v}, (∀ y ∈ v, HexadecimalDigit y) → v.length = 1 →
    Concat B (· = ['\\']) u → Concat B EscapeSequence (u ++ ['x'] ++ v)
  | [d], hv, _, ⟨s, _, hs, rfl, e⟩ => ⟨s, ['\\', 'x', d], hs, .hex _ $ .head d $ hv d $ .head _, by simp [e]⟩

theorem escape_last : Concat B (· = ['\\']) u → SimpleEscapeChar c ∨ OctalDigit c →
    Concat B EscapeSequence (u ++ [c])
  | ⟨s, _, hs, rfl, e⟩, hc =>
    ⟨s, ['\\', c], hs, hc.elim (.simple _ ⟨c, ·, rfl⟩) (.octal _ $ .one c ·), by simp [e]⟩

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

theorem identifier_one (h : Nondigit c := by decide) : Identifier [c] := .nondigit _ $ .inl ⟨c, h, rfl⟩

theorem identifier_u8 : Identifier ['u', '8'] := .tail_digit ['u'] '8' identifier_one (by decide)

theorem ppNumber_exponent : Concat PPNumber (Single ExponentChar) u → PPNumber u
  | ⟨s, _, hs, ⟨e, he, rfl⟩, hu⟩ => hu ▸ .tail_nondigit s [e] hs (.inl ⟨e, he.nondigit, rfl⟩)

/-! ### One character -/

/-- What is read on the way to a state. -/
abbrev On : Step State → List Char → Prop := automaton.On Read

/-- One branch of a state's `if` chain, and the rest of the chain. -/
theorem On.ite {p : Prop} [Decidable p] {a b : Step State} (h : p → On a u) (h' : On b u) : On (if p then a else b) u :=
  if hp : p then ite_eq_left hp ▸ h hp else ite_eq_right hp ▸ h'

theorem On.idRest (h : Identifier u) : On (idRest c) (u ++ [c]) :=
  .ite (Or.rec (IdPre.snoc (.inr h) $ .inl ⟨c, ·, rfl⟩) (.tail_digit u c h)) $
  .ite (concat_snoc $ .inr h) trivial

theorem On.numRest (h : PPNumber u) : On (numRest c) (u ++ [c]) :=
  .ite (Or.rec (.tail_digit u c h) (· ▸ .tail_dot u h)) $
  .ite (⟨u, [c], h, ⟨c, ·, rfl⟩, rfl⟩) $
  .ite (.tail_nondigit u [c] h $ .inl ⟨c, ·, rfl⟩) $
  .ite (concat_snoc h) trivial

theorem On.punctuatorStart : On (punctuatorStart c) ([] ++ [c]) :=
  .ite (fun hc => .punctuator $ by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hc <;> decide +kernel) $
  .ite (fun hc => show [c] ∈ eqWords by obtain rfl | rfl | rfl | rfl | rfl := hc <;> decide +kernel) $
  .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $
  .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) $ .ite (· ▸ rfl) trivial

/-- A universal character name after its backslash, back to `q`. -/
theorem On.ucn {q : State} (hq : ∀ {s x}, B s → UniversalCharacterName x → Read q (s ++ x))
    (h : Concat B (· = ['\\']) u) : On (ucn q c) (u ++ [c]) :=
  .ite (· ▸ fun _ hv hl => of_concat hq $ concat_u hv hl h) $
  .ite (· ▸ fun _ hv hl => of_concat hq $ concat_U hv hl h) trivial

/-- An escape sequence after its backslash, back to `q`. -/
theorem On.escape {q : State} (hq : ∀ {s x}, B s → EscapeSequence x → Read q (s ++ x))
    (h : Concat B (· = ['\\']) u) : On (escape q c) (u ++ [c]) :=
  .ite (of_concat hq ∘ escape_last h) $
  .ite (· ▸ fun _ hv hl => of_concat hq $ concat_x hv hl h) $
  .ucn (hq · $ .ucn _ ·) h

/-- **One character keeps what has been read**: the soundness of the automaton. -/
theorem read_step : ∀ {q : State} {u : List Char}, Read q u → On (step q c) (u ++ [c])
  | .start, _, rfl =>
    .ite (· ▸ rfl) $ .ite (Or.imp (· ▸ rfl) (· ▸ rfl)) $
    .ite (Identifier.nondigit _ $ .inl ⟨c, ·, rfl⟩) $ .ite (PPNumber.digit c) $
    .ite (⟨none, [], .nil, · ▸ rfl⟩) $ .ite (⟨none, · ▸ rfl⟩) $
    .ite (concat_snoc $ .inl rfl) $ .ite (· ▸ rfl) .punctuatorStart
  | .id, _, h => .idRest h
  | .u, _, rfl =>
    .ite (· ▸ rfl) $ .ite (⟨some ⟨_, .u⟩, [], .nil, · ▸ rfl⟩) $
    .ite (⟨some ⟨'u', .inr $ .inl rfl⟩, · ▸ rfl⟩) $ .idRest identifier_one
  | .u8, _, rfl =>
    .ite (⟨some ⟨_, .u8⟩, [], .nil, · ▸ rfl⟩) $ .idRest identifier_u8
  | .ul, _, .inl rfl =>
    .ite (⟨some ⟨_, .U⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'U', .inr $ .inr rfl⟩, · ▸ rfl⟩) $
    .idRest identifier_one
  | .ul, _, .inr rfl =>
    .ite (⟨some ⟨_, .L⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'L', .inl rfl⟩, · ▸ rfl⟩) $
    .idRest identifier_one
  | .num, _, h => .numRest h
  | .numE, _, h@⟨s, _, hs, ⟨e, he, rfl⟩, hu⟩ =>
    .ite (fun hc => show PPNumber (_ ++ [c]) by simpa [hu] using PPNumber.tail_sign s e c hs he hc) $
    .numRest $ ppNumber_exponent h
  | .idB,  _, h => .ucn (IdPre.snoc · $ .inr ·) h
  | .numB, _, h => .ucn (PPNumber.tail_nondigit _ _ · $ .inr ·) h
  | .chB,  _, h => .escape (CharPre.snoc · $ .inr ·) h
  | .strB, _, h => .escape (StrPre.snoc · $ .inr ·) h
  | .ch0, _, h =>
    .ite (CharPre.snoc (.of_ch0 h) $ .inl ⟨c, ·, rfl⟩) $ .ite (concat_snoc $ .of_ch0 h) trivial
  | .ch, _, h =>
    .ite (CharPre.snoc (.of_ch h) $ .inl ⟨c, ·, rfl⟩) $ .ite (concat_snoc $ .of_ch h) $
    .ite (· ▸ CharPre.close h) trivial
  | .str, _, h =>
    .ite (StrPre.snoc h $ .inl ⟨c, ·, rfl⟩) $ .ite (concat_snoc h) $ .ite (· ▸ StrPre.close h) trivial
  | .done, _, _ => trivial
  | .eqOnly, u, h =>
    .ite (Word.snoc · $ (show ∀ w ∈ eqWords, w ++ ['='] ∈ punctuatorWords by decide +kernel) u h) trivial
  | .dot,  _, rfl => .ite (PPNumber.dot_digit c) $ .ite (congrArg (['.', ·])) trivial
  | .pct,  _, rfl => .ite (Or.rec (Word.snoc ·) (Word.snoc ·)) $ .ite (congrArg (['%', ·])) trivial
  | .pctC, _, rfl => .ite (congrArg (['%', ':', ·])) trivial
  | .lt,   _, rfl =>
    .ite (mem_snoc (ws := eqWords) ·) $ .ite (Or.rec (Word.snoc ·) $ Or.rec (Word.snoc ·) (Word.snoc ·)) trivial
  | .gt,   _, rfl => .ite (mem_snoc (ws := eqWords) ·) $ .ite (Word.snoc ·) trivial
  | .minus, _, rfl => .ite (Or.rec (Word.snoc ·) $ Or.rec (Word.snoc ·) (Word.snoc ·)) trivial
  | .plus,  _, rfl | .amp, _, rfl | .pipe, _, rfl => .ite (Or.rec (Word.snoc ·) (Word.snoc ·)) trivial
  | .dot2,  _, rfl | .pctCP, _, rfl | .hash, _, rfl | .colon, _, rfl => .ite (Word.snoc ·) trivial

theorem Read.word {q : State} {u : List Char} (h : Read q u) (ha : accept q) : Word u :=
  match q, ha with
  | .id, _     => .inl h
  | .u, _      => .inl $ h ▸ identifier_one
  | .u8, _     => .inl $ h ▸ identifier_u8
  | .ul, _     => .inl $ h.elim (· ▸ identifier_one) (· ▸ identifier_one)
  | .num, _    => .inr $ .inl h
  | .numE, _   => .inr $ .inl $ ppNumber_exponent h
  | .done, _   => h
  | .eqOnly, _ => .punctuator $ (show ∀ w ∈ eqWords, w ∈ punctuatorWords by decide +kernel) u h
  | .dot, _ | .minus, _ | .plus, _ | .amp, _ | .pipe, _ | .pct, _ | .pctC, _ | .lt, _ | .gt, _
  | .hash, _ | .colon, _ => .punctuator $ h ▸ by decide +kernel

end

/-- **What the automaton reads is a word.** -/
public
theorem sound {w : List Char} (h : automaton.Lang (.to .start) w) : Word w :=
  let ⟨_, ha, h⟩ := automaton.invariant (q := .start) read_step rfl h
  h.word ha

end Token
