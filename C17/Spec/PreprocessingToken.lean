import C17.Spec.Characters
import C17.Spec.Grammar

/-! # Preprocessing tokens (6.4, A.1)

The lexical grammar of preprocessing tokens, over logical source lines: the characters after
translation phases 1 and 2 (5.1.1.2), with end-of-line indicators mapped to new-line characters,
trigraph sequences replaced, and lines spliced. This is the syntax only. Where the standard leaves
behavior open, the definition says so with a tag from `Behavior` (**UB** undefined, **ID**
implementation-defined, **LS** locale-specific, **CV** constraint, **DD** deduced here):

* **ID 5.1.1.2p1, phase 1** `Behavior.sourceCharacters` and **LS 5.2.1p1**
  `Behavior.extendedCharacters`: every `Char` is a member of the source character set; those
  outside the basic character set are its extended characters. So a stray carriage return, which
  phase 1 should have mapped, is a preprocessing token of the last kind.
* **UB 5.1.1.2p1, phase 3** `Behavior.partialToken`, at `PreprocessingToken.other`.
* **DD 6.4p4** `Behavior.headerOverString` and `Behavior.longestOverHeader`, at
  `PreprocessingToken`: the choices among kinds that do not change which words are tokens. -/

/-! ## Universal character names (6.4.3) -/

inductive HexQuad : List Char → Prop
  | mk a b c d : HexadecimalDigit a → HexadecimalDigit b → HexadecimalDigit c →
      HexadecimalDigit d → HexQuad [a, b, c, d]

/-- **CV 6.4.3p2** `Behavior.ucnShortIdentifier`: which characters a universal character name may
name is a constraint, not syntax, so it is not checked here. -/
inductive UniversalCharacterName : List Char → Prop
  | u q : HexQuad q → UniversalCharacterName ('\\' :: 'u' :: q)
  | U q₁ q₂ : HexQuad q₁ → HexQuad q₂ → UniversalCharacterName ('\\' :: 'U' :: (q₁ ++ q₂))

/-! ## Identifiers (6.4.2.1) -/

def Nondigit (c : Char) : Prop := c = '_' ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')

instance : DecidablePred Nondigit := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- `identifier-nondigit`.

* **ID 6.4.2.1p1, 6.4.2.1p3** `Behavior.identifierCharacters`: there are no other
  implementation-defined characters: `$` and extended characters are tokens of the last kind, as
  in the example of 6.4.7p4.
* **UB 6.4.2.1p3** `Behavior.ucnInIdentifier`: universal character names outside Annex D.1, or
  from D.2 first, are syntax here; their behavior is undefined. -/
def IdentifierNondigit (w : List Char) : Prop := Single Nondigit w ∨ UniversalCharacterName w

inductive Identifier : List Char → Prop
  | nondigit n : IdentifierNondigit n → Identifier n
  | tail_nondigit s n : Identifier s → IdentifierNondigit n → Identifier (s ++ n)
  | tail_digit s d : Identifier s → Digit d → Identifier (s ++ [d])

/-! ## Preprocessing numbers (6.4.8) -/

/-- `sign` (6.4.4.2) -/
def Sign (c : Char) : Prop := c = '+' ∨ c = '-'

inductive PPNumber : List Char → Prop
  | digit d : Digit d → PPNumber [d]
  | dot_digit d : Digit d → PPNumber ['.', d]
  | tail_digit s d : PPNumber s → Digit d → PPNumber (s ++ [d])
  | tail_nondigit s n : PPNumber s → IdentifierNondigit n → PPNumber (s ++ n)
  /-- `pp-number e sign`, `pp-number E sign`, `pp-number p sign`, and `pp-number P sign` -/
  | tail_sign s e c : PPNumber s → (e = 'e' ∨ e = 'E' ∨ e = 'p' ∨ e = 'P') → Sign c →
      PPNumber (s ++ [e, c])
  | tail_dot s : PPNumber s → PPNumber (s ++ ['.'])

/-! ## Character constants (6.4.4.4) -/

/-- `simple-escape-sequence: one of \' \" \? \\ \a \b \f \n \r \t \v` -/
def SimpleEscapeSequence (w : List Char) : Prop :=
  ∃ c ∈ ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v'], w = ['\\', c]

/-- **DD 6.4.4.4p7** `Behavior.escapeDigits`: followed by more octal digits, this derives a
`c-char-sequence` in more than one way; the value takes the longest escape sequence. -/
inductive OctalEscapeSequence : List Char → Prop
  | one a : OctalDigit a → OctalEscapeSequence ['\\', a]
  | two a b : OctalDigit a → OctalDigit b → OctalEscapeSequence ['\\', a, b]
  | three a b c : OctalDigit a → OctalDigit b → OctalDigit c → OctalEscapeSequence ['\\', a, b, c]

/-- **DD 6.4.4.4p7** `Behavior.escapeDigits`, as for `OctalEscapeSequence`. -/
inductive HexadecimalEscapeSequence : List Char → Prop
  | head d : HexadecimalDigit d → HexadecimalEscapeSequence ['\\', 'x', d]
  | tail s d : HexadecimalEscapeSequence s → HexadecimalDigit d →
      HexadecimalEscapeSequence (s ++ [d])

/-- **DD 6.4.4.4p8 (footnote 78)** `Behavior.invalidEscape`: a backslash followed by another
character is no escape sequence, so a character constant or string literal with one is no token;
its quote is a preprocessing token of the last kind (`Behavior.quoteOther`). -/
def EscapeSequence (w : List Char) : Prop :=
  SimpleEscapeSequence w ∨ OctalEscapeSequence w ∨ HexadecimalEscapeSequence w ∨
    UniversalCharacterName w

/-- `c-char`: any member of the source character set except the single-quote `'`, backslash `\`,
or new-line character; or an escape sequence. -/
def CChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

/-- `' c-char-sequence '`, `L' c-char-sequence '`, `u' c-char-sequence '`, and
`U' c-char-sequence '`.

**DD 6.4.4.4p1** `Behavior.noU8CharacterConstant`: no `u8`, so `u8'x'` is an identifier and a
character constant. -/
inductive CharacterConstant : List Char → Prop
  | mk (p : Opt fun c => c = 'L' ∨ c = 'u' ∨ c = 'U') s : Sequence CChar s →
      CharacterConstant (p ++ '\'' :: (s ++ ['\'']))

/-! ## String literals (6.4.5) -/

def EncodingPrefix (w : List Char) : Prop := w = ['u', '8'] ∨ w = ['u'] ∨ w = ['U'] ∨ w = ['L']

/-- `s-char`: any member of the source character set except the double-quote `"`, backslash `\`,
or new-line character; or an escape sequence. -/
def SChar (w : List Char) : Prop :=
  Single (fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') w ∨ EscapeSequence w

inductive StringLiteral : List Char → Prop
  | mk (p : Opt EncodingPrefix) (s : Opt (Sequence SChar)) : StringLiteral (p ++ '"' :: (s ++ ['"']))

/-! ## Punctuators (6.4.6) -/

def punctuators : List String :=
  ["[", "]", "(", ")", "{", "}", ".", "->",
   "++", "--", "&", "*", "+", "-", "~", "!",
   "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "^", "|", "&&", "||",
   "?", ":", ";", "...",
   "=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|=",
   ",", "#", "##",
   "<:", ":>", "<%", "%>", "%:", "%:%:"]

/-- `punctuator: one of` the `punctuators`. -/
def Punctuator (w : List Char) : Prop := w ∈ punctuators.map String.toList

/-! ## Header names (6.4.7) -/

/-- `h-char`: any member of the source character set except the new-line character and `>` -/
def HChar (c : Char) : Prop := c ≠ '\n' ∧ c ≠ '>'

/-- `q-char`: any member of the source character set except the new-line character and `"` -/
def QChar (c : Char) : Prop := c ≠ '\n' ∧ c ≠ '"'

/-- `< h-char-sequence >` and `" q-char-sequence "`.

* **UB 6.4.7p3** `Behavior.headerNameCharacters`: `'`, `\`, `"`, `//` or `/*` within the angle
  brackets, or `'`, `\`, `//` or `/*` within the quotes.
* **DD 6.4.9p1, 6.4.7p3** `Behavior.commentInHeaderName`: `//` and `/*` within are part of the
  header name, not comments. -/
inductive HeaderName : List Char → Prop
  | angle s : Sequence (Single HChar) s → HeaderName ('<' :: (s ++ ['>']))
  | quote s : Sequence (Single QChar) s → HeaderName ('"' :: (s ++ ['"']))

/-! ## Preprocessing tokens (6.4) -/

/-- `preprocessing-token`, where header names are recognized only if `header`.

* **ID 6.4p4, 6.4.7p3** `Behavior.headerContext`: header names are recognized within `#include`
  directives, and in implementation-defined places within `#pragma` directives; whoever lexes
  says which, as `header`.
* **DD 6.4p4** `Behavior.headerOverString`: a word that is both a header name and a string literal
  is a header name; both constructors apply, and whoever reads the kind takes `header_name`.
* **DD 6.4p4** `Behavior.longestOverHeader`: the longest token comes first, so a header name never
  wins over a longer string literal. -/
inductive PreprocessingToken (header : Bool) : List Char → Prop
  | header_name w : header → HeaderName w → PreprocessingToken header w
  | identifier w : Identifier w → PreprocessingToken header w
  | pp_number w : PPNumber w → PreprocessingToken header w
  | character_constant w : CharacterConstant w → PreprocessingToken header w
  | string_literal w : StringLiteral w → PreprocessingToken header w
  | punctuator w : Punctuator w → PreprocessingToken header w
  /-- each non-white-space character that cannot be one of the above

  * **DD 6.4p1, 6.4p3** `Behavior.otherCategory`: "cannot be one of the above" reads as: `[c]` is
    of no other kind.
  * **UB 6.4p3** `Behavior.quoteOther`: `c` is `'` or `"`. **UB 5.1.1.2p1, phase 3; 4p2**
    `Behavior.partialToken`: an unterminated character constant or string literal ends up so.
  * **UB 5.2.1p3** `Behavior.nonBasicCharacter`: `c` is outside the basic source character set and
    phase 7 converts it to a token. -/
  | other c : ¬WhiteSpace c → ¬HeaderName [c] → ¬Identifier [c] → ¬PPNumber [c] →
      ¬CharacterConstant [c] → ¬StringLiteral [c] → ¬Punctuator [c] → PreprocessingToken header [c]

/-! ## What words start and continue with

Which characters each kind of preprocessing token starts with, and which an identifier or a
preprocessing number can hold: what a reader needs to know where a token must end. -/

theorem HeaderName.head {c w} (h : HeaderName (c :: w)) : c = '<' ∨ c = '"' := by
  cases h <;> simp

theorem UniversalCharacterName.chars {w} (h : UniversalCharacterName w) :
    ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y := by
  have hq : ∀ {q}, HexQuad q → ∀ y ∈ q, HexadecimalDigit y := by
    intro q h; cases h; simp_all
  cases h with
  | u q h =>
    simp only [List.mem_cons]
    rintro y (rfl | rfl | hy)
    · exact .inl rfl
    · simp [Nondigit]
    · exact .inr (.inr (hq h y hy))
  | U q₁ q₂ h₁ h₂ =>
    simp only [List.mem_cons, List.mem_append]
    rintro y (rfl | rfl | hy | hy)
    · exact .inl rfl
    · simp [Nondigit]
    · exact .inr (.inr (hq h₁ y hy))
    · exact .inr (.inr (hq h₂ y hy))

theorem Identifier.chars {w} (h : Identifier w) :
    ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y := by
  have hn : ∀ {n}, IdentifierNondigit n → ∀ y ∈ n, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
    | _, .inl ⟨c, hc, rfl⟩ => by simp_all
    | _, .inr h => h.chars
  induction h with
  | nondigit n h => exact hn h
  | tail_nondigit s n _ h ih =>
    simp only [List.mem_append]
    rintro y (hy | hy)
    · exact ih y hy
    · exact hn h y hy
  | tail_digit s d _ h ih =>
    simp only [List.mem_append, List.mem_singleton]
    rintro y (hy | rfl)
    · exact ih y hy
    · exact .inr (.inr (.inl h))

theorem Identifier.head {w} (h : Identifier w) : ∃ c v, w = c :: v ∧ (Nondigit c ∨ c = '\\') := by
  induction h with
  | nondigit n h =>
    rcases h with ⟨c, hc, rfl⟩ | h
    · exact ⟨c, [], rfl, .inl hc⟩
    · cases h <;> exact ⟨_, _, rfl, .inr rfl⟩
  | tail_nondigit _ _ _ _ ih | tail_digit _ _ _ _ ih =>
    obtain ⟨c, v, rfl, h⟩ := ih
    exact ⟨c, _, List.cons_append .., h⟩

theorem CharacterConstant.head {w} (h : CharacterConstant w) :
    ∃ c v, w = c :: v ∧ (c = 'L' ∨ c = 'u' ∨ c = 'U' ∨ c = '\'') := by
  obtain ⟨p, s, _⟩ := h
  rcases p with _ | ⟨c, hc⟩
  · exact ⟨_, _, rfl, by simp⟩
  · exact ⟨c, _, rfl, by rcases hc with rfl | rfl | rfl <;> simp⟩

theorem StringLiteral.head {w} (h : StringLiteral w) :
    ∃ c v, w = c :: v ∧ (c = 'u' ∨ c = 'U' ∨ c = 'L' ∨ c = '"') := by
  obtain ⟨p, s⟩ := h
  rcases p with _ | ⟨p, hp⟩
  · exact ⟨_, _, rfl, by simp⟩
  · rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by simp⟩

theorem PPNumber.head {w} (h : PPNumber w) :
    ∃ c v, w = c :: v ∧ (Digit c ∨ (c = '.' ∧ ∃ d u, v = d :: u ∧ Digit d)) := by
  have tail {s} (x : List Char) :
      (∃ c v, s = c :: v ∧ (Digit c ∨ (c = '.' ∧ ∃ d u, v = d :: u ∧ Digit d))) →
      ∃ c v, s ++ x = c :: v ∧ (Digit c ∨ (c = '.' ∧ ∃ d u, v = d :: u ∧ Digit d))
    | ⟨c, v, e, .inl hc⟩ => ⟨c, v ++ x, by rw [e, List.cons_append], .inl hc⟩
    | ⟨c, v, e, .inr ⟨hc, d, u, hv, hd⟩⟩ =>
      ⟨c, v ++ x, by rw [e, List.cons_append], .inr ⟨hc, d, u ++ x, by rw [hv, List.cons_append], hd⟩⟩
  induction h with
  | digit d h => exact ⟨d, [], rfl, .inl h⟩
  | dot_digit d h => exact ⟨'.', [d], rfl, .inr ⟨rfl, d, [], rfl, h⟩⟩
  | tail_digit _ _ _ _ ih | tail_nondigit _ _ _ _ ih | tail_sign _ _ _ _ _ _ ih | tail_dot _ _ ih =>
    exact tail _ ih

theorem PPNumber.chars {w} (h : PPNumber w) :
    ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y ∨ y = '.' ∨ y = '+' ∨ y = '-' := by
  induction h with
  | digit d h => simp_all [HexadecimalDigit]
  | dot_digit d h => simp_all [HexadecimalDigit]
  | tail_digit s d _ h ih =>
    simp only [List.mem_append, List.mem_singleton]
    rintro y (hy | rfl)
    · exact ih y hy
    · exact .inr (.inr (.inl (.inl h)))
  | tail_nondigit s n _ h ih =>
    simp only [List.mem_append]
    rintro y (hy | hy)
    · exact ih y hy
    · rcases h with ⟨c, hc, rfl⟩ | h
      · simp_all
      · rcases h.chars y hy with h | h | h <;> simp_all
  | tail_sign s e c _ he hc ih =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (hy | rfl | rfl)
    · exact ih y hy
    · rcases he with rfl | rfl | rfl | rfl <;> simp [Nondigit]
    · rcases hc with rfl | rfl <;> simp
  | tail_dot s _ ih =>
    simp only [List.mem_append, List.mem_singleton]
    rintro y (hy | rfl)
    · exact ih y hy
    · simp

theorem CharacterConstant.split {w} (h : CharacterConstant w) :
    ∃ p r, (∀ y ∈ p, y = 'L' ∨ y = 'u' ∨ y = 'U') ∧ w = p ++ '\'' :: r := by
  obtain ⟨p, s, _⟩ := h
  rcases p with _ | ⟨c, hc⟩
  · exact ⟨[], _, nofun, rfl⟩
  · exact ⟨[c], _, by simpa using hc, rfl⟩

theorem StringLiteral.split {w} (h : StringLiteral w) :
    ∃ p r, (∀ y ∈ p, y = 'u' ∨ y = '8' ∨ y = 'U' ∨ y = 'L') ∧ w = p ++ '"' :: r := by
  obtain ⟨p, s⟩ := h
  rcases p with _ | ⟨p, hp⟩
  · exact ⟨[], _, nofun, rfl⟩
  · refine ⟨p, _, ?_, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- The characters punctuators start with: each is a punctuator by itself. -/
def punctuatorHeads : List Char := "[](){}.-+&*~!/%<>^|?:;=,#".toList

theorem Punctuator.head {c w} (h : Punctuator (c :: w)) : c ∈ punctuatorHeads :=
  (by decide : ∀ p ∈ punctuators.map String.toList, ∀ c ∈ p.head?, c ∈ punctuatorHeads) _ h c rfl

theorem Punctuator.single {c} (h : c ∈ punctuatorHeads) : Punctuator [c] :=
  (by decide : ∀ c ∈ punctuatorHeads, [c] ∈ punctuators.map String.toList) c h
/-! ## Where preprocessing tokens end

What a reader needs to know that a token ends: no preprocessing token goes on past a certain
character. These are the facts the fast path of phase 3 rests on. -/

namespace PreprocessingToken

variable {header : Bool}

theorem Identifier.append {u w} (hu : Identifier u) (hw : ∀ y ∈ w, Nondigit y ∨ Digit y) :
    Identifier (u ++ w) := by
  induction w generalizing u with
  | nil => simpa using hu
  | cons y w ih =>
    have hy : Identifier (u ++ [y]) := (hw y (.head _)).elim
      (fun h => .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)) (fun h => .tail_digit _ _ hu h)
    simpa using ih hy fun z hz => hw z (.tail _ hz)

theorem PPNumber.append {u w} (hu : PPNumber u) (hw : ∀ y ∈ w, Nondigit y ∨ Digit y ∨ y = '.') :
    PPNumber (u ++ w) := by
  induction w generalizing u with
  | nil => simpa using hu
  | cons y w ih =>
    have hy : PPNumber (u ++ [y]) := by
      rcases hw y (.head _) with h | h | rfl
      · exact .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)
      · exact .tail_digit _ _ hu h
      · exact .tail_dot _ hu
    simpa using ih hy fun z hz => hw z (.tail _ hz)

/-- A word `v ++ e :: x`, all of `v` in `P`, and `e` neither in `P` nor `q`, is not `p ++ q :: r`
with all of `p` in `P`: the first `q` is not where it would have to be. -/
theorem split_absurd {P : Char → Prop} {v e x p q r} (hv : ∀ y ∈ v, P y) (he : ¬P e) (heq : e ≠ q)
    (hq : ¬P q) (hp : ∀ y ∈ p, P y) (h : v ++ e :: x = p ++ q :: r) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨_ | ⟨y, a⟩, e₁, e₂⟩ | ⟨_ | ⟨y, b⟩, e₁, e₂⟩
  · exact heq (List.cons.inj e₂).1
  · obtain ⟨rfl, -⟩ := List.cons.inj e₂
    exact he (hp _ (e₁ ▸ List.mem_append_right _ (.head _)))
  · exact heq (List.cons.inj e₂).1.symm
  · obtain ⟨rfl, -⟩ := List.cons.inj e₂
    exact hq (hv _ (e₁ ▸ List.mem_append_right _ (.head _)))

/-- **An identifier ends** before a character that continues no identifier and is no quote (a quote
could make it an encoding prefix). -/
theorem identifier_stop {a w e x}
    (ha : Nondigit a ∧ ¬Digit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '.')
    (hw : ∀ y ∈ w, Nondigit y ∨ Digit y)
    (he : ¬Nondigit e ∧ ¬HexadecimalDigit e ∧ e ≠ '\\' ∧ e ≠ '\'' ∧ e ≠ '"') :
    ¬PreprocessingToken header (a :: w ++ e :: x) := by
  have hv : ∀ y ∈ a :: w, Nondigit y ∨ Digit y
    | _, .head _ => .inl ha.1
    | y, .tail _ hy => hw y hy
  have hne : ¬(Nondigit e ∨ Digit e) := fun h => h.elim he.1 fun hd => he.2.1 (.inl hd)
  intro h
  generalize hu : a :: w ++ e :: x = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h
                          · exact ha.2.2.2.1 h
                          · exact ha.2.2.2.2.1 h
  | identifier _ hi =>
    rcases hi.chars e (hu ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (.head _))) with h | h | h
    · exact he.2.2.1 h
    · exact he.1 h
    · exact he.2.1 h
  | pp_number _ hp =>
    obtain ⟨c, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨rfl, -⟩
    · exact ha.2.1 h
    · exact ha.2.2.2.2.2 rfl
  | character_constant _ hc =>
    obtain ⟨p, r, hp, e'⟩ := hc.split
    exact split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.1 (by decide)
      (fun y hy => by rcases hp y hy with rfl | rfl | rfl <;> decide) (hu.trans e')
  | string_literal _ hs =>
    obtain ⟨p, r, hp, e'⟩ := hs.split
    exact split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.2 (by decide)
      (fun y hy => by rcases hp y hy with rfl | rfl | rfl | rfl <;> decide) (hu.trans e')
  | punctuator _ hp => subst hu; exact ha.2.2.1 (Punctuator.head hp)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

/-- **A preprocessing number ends** before a character that continues none: no letter, digit,
`_`, `.`, `\`, or sign. -/
theorem number_stop {a w e x}
    (ha : Digit a ∧ ¬Nondigit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧ a ≠ '\\' ∧
      a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (he : ¬(e = '\\' ∨ Nondigit e ∨ HexadecimalDigit e ∨ e = '.' ∨ e = '+' ∨ e = '-')) :
    ¬PreprocessingToken header (a :: w ++ e :: x) := by
  intro h
  generalize hu : a :: w ++ e :: x = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h
                          · exact ha.2.2.2.1 h
                          · exact ha.2.2.2.2.1 h
  | identifier _ hi =>
    obtain ⟨c, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h
    · exact ha.2.1 h
    · exact ha.2.2.2.2.2.2.1 h
  | pp_number _ hp => exact he (hp.chars e (hu ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (.head _))))
  | character_constant _ hc =>
    obtain ⟨c, v, e', h⟩ := hc.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact ha.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.2.2.2.2.2 h
    · exact ha.2.2.2.2.2.1 h
  | string_literal _ hs =>
    obtain ⟨c, v, e', h⟩ := hs.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact ha.2.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.2.2.2.2.2 h
    · exact ha.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.1 h
  | punctuator _ hp => subst hu; exact ha.2.2.1 (Punctuator.head hp)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

theorem Punctuator.solo {c w} (hc : c ∈ "[](){}~,;".toList) (h : Punctuator (c :: w)) : w = [] := by
  have := (by decide : ∀ p ∈ punctuators.map String.toList, ∀ c ∈ p.head?,
    c ∈ "[](){}~,;".toList → p.length = 1) _ h c rfl hc
  simpa using this

/-- **From a punctuator's first character, only punctuators start** — but for `<`, `.` and `/`. -/
theorem punctuator_of {a v}
    (ha : a ∈ punctuatorHeads ∧ ¬Nondigit a ∧ ¬HexadecimalDigit a ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧
      a ≠ '.' ∧ a ≠ '\\' ∧ a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (h : PreprocessingToken header (a :: v)) : Punctuator (a :: v) := by
  generalize hu : a :: v = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h
                          · exact (ha.2.2.2.1 h).elim
                          · exact (ha.2.2.2.2.1 h).elim
  | identifier _ hi =>
    obtain ⟨c, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h
    · exact (ha.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.1 h).elim
  | pp_number _ hp =>
    obtain ⟨c, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨h, -⟩
    · exact (ha.2.2.1 (.inl h)).elim
    · exact (ha.2.2.2.2.2.2.1 h).elim
  | character_constant _ hc =>
    obtain ⟨c, v, e', h⟩ := hc.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact (ha.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.2.2 h).elim
    · exact (ha.2.2.2.2.2.1 h).elim
  | string_literal _ hs =>
    obtain ⟨c, v, e', h⟩ := hs.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact (ha.2.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.2.2 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.1 h).elim
  | punctuator _ hp => exact hu ▸ hp
  | other c _ _ _ _ _ _ hp =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu
    exact (hp (Punctuator.single ha.1)).elim

/-! ### Literals

A quote that ends a literal cannot sit inside a longer one: within the characters of a literal a
quote follows a backslash. -/

theorem Sequence.mem_single {p : Char → Prop} {s} (h : Sequence (Single p) s) : ∀ c ∈ s, p c := by
  induction h with
  | single w h => obtain ⟨c, hc, rfl⟩ := h; simpa using hc
  | tail s w _ h ih =>
    obtain ⟨c, hc, rfl⟩ := h
    simp only [List.mem_append, List.mem_singleton]
    rintro d (hd | rfl)
    · exact ih d hd
    · exact hc

theorem EscapeSequence.head {w} (h : EscapeSequence w) : ∃ r, w = '\\' :: r := by
  rcases h with ⟨c, -, rfl⟩ | h | h | h
  · exact ⟨_, rfl⟩
  · cases h <;> exact ⟨_, rfl⟩
  · induction h with
    | head => exact ⟨_, rfl⟩
    | tail s d _ _ ih => obtain ⟨r, rfl⟩ := ih; exact ⟨_, rfl⟩
  · cases h <;> exact ⟨_, rfl⟩

/-- Characters other than `q`, and escape sequences, one after another: there a `q` follows a
backslash, so it is not after characters none of which is a backslash. -/
theorem Star.quote_escaped {P : Char → Prop} {q : Char} (hq : ¬P q) (hb : q ≠ '\\') {z}
    (h : Star (fun u => Single P u ∨ EscapeSequence u) z) :
    ∀ w y, z = w ++ q :: y → (∀ c ∈ w, c ≠ '\\') → False := by
  induction h with
  | nil => intro w y e; simp at e
  | cons hu _ ih =>
    intro w y e hw
    rcases List.append_eq_append_iff.mp e with ⟨a, e₁, e₂⟩ | ⟨_ | ⟨d, b⟩, e₁, e₂⟩
    · exact ih a y e₂ fun c hc => hw c (e₁ ▸ List.mem_append_right _ hc)
    · simp only [List.append_nil, List.nil_append] at e₁ e₂
      exact ih [] y e₂.symm nofun
    · obtain ⟨rfl, -⟩ := List.cons.inj e₂
      rcases hu with ⟨c, hc, e'⟩ | he
      · rw [e'] at e₁
        cases w with
        | nil => obtain ⟨rfl, -⟩ := List.cons.inj e₁; exact hq hc
        | cons => simp at e₁
      · obtain ⟨r, e'⟩ := EscapeSequence.head he
        rw [e'] at e₁
        cases w with
        | nil => exact hb (List.cons.inj e₁).1.symm
        | cons v w => exact hw v (.head _) (List.cons.inj e₁).1.symm

theorem Star.of_chars {P : Char → Prop} {E : List Char → Prop} {w} (h : ∀ c ∈ w, P c) :
    Star (fun u => Single P u ∨ E u) w := by
  induction w with
  | nil => exact .nil
  | cons c w ih => exact .cons (u := [c]) (.inl ⟨c, h c (.head _), rfl⟩) (ih fun d hd => h d (.tail _ hd))

/-- The quote that ends `s` and then `q`: if `s ++ [q]` is `w ++ q :: c :: x`, that `q` is in `s`. -/
theorem split_quote {s w x : List Char} {q c} (e : s ++ [q] = w ++ q :: c :: x) :
    ∃ b, s = w ++ q :: b := by
  rcases List.append_eq_append_iff.mp e with ⟨a, -, e₂⟩ | ⟨_ | ⟨d, b⟩, e₁, e₂⟩
  · have := congrArg List.length e₂; simp at this; omega
  · simp at e₂
  · obtain ⟨rfl, -⟩ := List.cons.inj e₂; exact ⟨b, e₁⟩

theorem StringLiteral.of_chars {w} (hw : ∀ c ∈ w, c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') :
    StringLiteral ('"' :: (w ++ ['"'])) := by
  cases w with
  | nil => exact .mk none none
  | cons c w =>
    have : Sequence SChar (c :: w) :=
      (Sequence.iff_star' fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
        fun h => match EscapeSequence.head h with | ⟨_, e⟩ => nomatch e).mpr ⟨Star.of_chars hw, nofun⟩
    exact .mk none (some ⟨_, this⟩)

theorem CharacterConstant.of_chars {w} (hw : ∀ c ∈ w, c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n')
    (hn : w ≠ []) : CharacterConstant ('\'' :: (w ++ ['\''])) :=
  .mk none w <| (Sequence.iff_star' fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
    fun h => match EscapeSequence.head h with | ⟨_, e⟩ => nomatch e).mpr ⟨Star.of_chars hw, hn⟩

/-- **A string literal ends at its closing quote**, when no backslash comes before it: no
preprocessing token goes on past it, header names included. -/
theorem string_stop {header : Bool} {w c x} (hw : ∀ y ∈ w, y ≠ '"' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('"' :: (w ++ ['"']) ++ c :: x) := by
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  intro h
  generalize hu : '"' :: (w ++ ['"']) ++ c :: x = u at h
  have e : ∀ {s : List Char}, '"' :: (s ++ ['"']) = u → ∃ b, s = w ++ '"' :: b := by
    intro s e'
    rw [← hu] at e'
    exact split_quote (by simpa using e')
  cases h with
  | header_name _ _ hn =>
    cases hn with
    | angle => simp at hu
    | quote s hs =>
      obtain ⟨b, rfl⟩ := e rfl
      exact (Sequence.mem_single hs '"' (by simp)).2 rfl
  | identifier _ hi =>
    obtain ⟨d, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  | pp_number _ hp =>
    obtain ⟨d, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  | character_constant _ hc =>
    obtain ⟨d, v, e', h⟩ := hc.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h <;> exact absurd h (by decide)
  | string_literal _ hs =>
    obtain ⟨p, s⟩ := hs
    rcases p with _ | ⟨p, hp⟩
    · rcases s with _ | ⟨s, hs⟩
      · obtain ⟨b, e'⟩ := e (s := []) rfl
        simp at e'
      · obtain ⟨b, rfl⟩ := e rfl
        obtain ⟨u₁, v₁, hu₁, hv₁, e₁⟩ := Sequence.iff_star.mp hs
        exact Star.quote_escaped (P := fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
          (.cons hu₁ hv₁) w b e₁.symm hb
    · rcases hp with rfl | rfl | rfl | rfl <;> simp at hu
  | punctuator _ hp =>
    subst hu
    exact absurd (Punctuator.head hp) (by decide)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

/-- **A character constant ends at its closing quote**, when no backslash comes before it. -/
theorem char_stop {header : Bool} {w c x} (hw : ∀ y ∈ w, y ≠ '\'' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('\'' :: (w ++ ['\'']) ++ c :: x) := by
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  intro h
  generalize hu : '\'' :: (w ++ ['\'']) ++ c :: x = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h <;> exact absurd h (by decide)
  | identifier _ hi =>
    obtain ⟨d, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h <;> exact absurd h (by decide)
  | pp_number _ hp =>
    obtain ⟨d, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨h, -⟩ <;> exact absurd h (by decide)
  | character_constant _ hc =>
    obtain ⟨p, s, hs⟩ := hc
    rcases p with _ | ⟨p, hp⟩
    · obtain ⟨b, rfl⟩ : ∃ b, s = w ++ '\'' :: b := by
        apply split_quote (c := c) (x := x)
        simp at hu
        simpa using hu.symm
      obtain ⟨u₁, v₁, hu₁, hv₁, e₁⟩ := Sequence.iff_star.mp hs
      exact Star.quote_escaped (P := fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
        (.cons hu₁ hv₁) w b e₁.symm hb
    · rcases hp with rfl | rfl | rfl <;> simp at hu
  | string_literal _ hs =>
    obtain ⟨d, v, e', h⟩ := hs.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h <;> exact absurd h (by decide)
  | punctuator _ hp =>
    subst hu
    exact absurd (Punctuator.head hp) (by decide)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

end PreprocessingToken
