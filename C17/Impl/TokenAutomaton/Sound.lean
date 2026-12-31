module

public import C17.Impl.TokenAutomaton
public import C17.Theory.PreprocessingToken

/-! # What the automaton of preprocessing tokens reads is a word

Each state says what it has read (`Read`), and each character keeps that (`read_step`). -/

namespace Token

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

theorem identifier_one (h : Nondigit c := by decide) : Identifier [c] := .nondigit _ $ .inl ⟨c, h, rfl⟩

theorem identifier_u8 : Identifier ['u', '8'] := .tail_digit ['u'] '8' identifier_one (by decide)

theorem ppNumber_exponent : Concat PPNumber (Single ExponentChar) u → PPNumber u
  | ⟨s, _, hs, ⟨e, he, rfl⟩, hu⟩ => hu ▸ .tail_nondigit s [e] hs (.inl ⟨e, he.nondigit, rfl⟩)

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
    .ite (⟨some ⟨'u', .inr $ .inl rfl⟩, · ▸ rfl⟩) $ .idRest $ identifier_one
  | .u8, _, rfl =>
    .ite (⟨some ⟨_, .u8⟩, [], .nil, · ▸ rfl⟩) $ .idRest $ identifier_u8
  | .ul, _, .inl rfl =>
    .ite (⟨some ⟨_, .U⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'U', .inr $ .inr rfl⟩, · ▸ rfl⟩) $
    .idRest $ identifier_one
  | .ul, _, .inr rfl =>
    .ite (⟨some ⟨_, .L⟩, [], .nil, · ▸ rfl⟩) $ .ite (⟨some ⟨'L', .inl rfl⟩, · ▸ rfl⟩) $
    .idRest $ identifier_one
  | .num, _, h => .numRest h
  | .numE, _, h@⟨s, _, hs, ⟨e, he, rfl⟩, hu⟩ =>
    .ite (fun hc => show PPNumber (_ ++ [c]) by simpa [hu] using PPNumber.tail_sign s e c hs he hc) $
    .numRest $ ppNumber_exponent h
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
  | .id,   _, h, _ => .inl h
  | .u,    _, rfl, _ | .ul, _, .inl rfl, _ | .ul, _, .inr rfl, _ => .inl identifier_one
  | .u8,   _, rfl, _ => .inl identifier_u8
  | .num,  _, h, _ => .inr $ .inl h
  | .numE, _, h, _ => .inr $ .inl $ ppNumber_exponent h
  | .done, _, h, _ => h
  | .eqOnly, u, h, _ => .punctuator $ (show ∀ w ∈ eqWords, w ∈ punctuatorWords by decide) u h
  | .dot,  _, rfl, _ | .minus, _, rfl, _ | .plus, _, rfl, _ | .amp, _, rfl, _ | .pipe, _, rfl, _
  | .pct,  _, rfl, _ | .pctC,  _, rfl, _ | .lt,   _, rfl, _ | .gt,  _, rfl, _ | .hash, _, rfl, _
  | .colon, _, rfl, _ => .punctuator $ by decide

end

/-- **What the automaton reads is a word.** -/
public
theorem sound {w : List Char} (h : automaton.Lang .start w) : Word w :=
  let ⟨_, e, ha⟩ := (Option.any_eq_true ..).mp h
  Read.word (automaton.invariant (P := Read) (q := .start) (u := []) read_step rfl e) ha

end Token
