module

public import C17.Decidable.PreprocessingToken
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

@[expose] public section

/-! # Lexing preprocessing tokens (6.4): character classes and universal character names

Each kind of preprocessing token gets a lexer, built from combinators, with a proof that it lexes
the language of the grammar. Where the grammar's choices overlap (an identifier `L` against a
character constant `L'x'`, the punctuator `.` against the pp-number `.5`), the longer match wins;
elsewhere the first character decides.

The lexers take four modules. This one has the character classes they share and universal
character names; `IdentNumberLexer` has identifiers, pp-numbers, punctuators and header names;
`LiteralLexer` has character constants and string literals; `PreprocessingTokenLexer` puts them
together. -/

open FiniteStream Lexer

/-! ## Character classes -/

/-- The letters of *pp-number* `e` *sign* and its kin (§6.4.8p1). -/
def ExponentChar (c : Char) : Prop := c = 'e' ∨ c = 'E' ∨ c = 'p' ∨ c = 'P'
/-- A *nondigit* that cannot start `e` *sign* and its kin. -/
def NonexponentNondigit (c : Char) : Prop := Nondigit c ∧ ¬ExponentChar c
/-- The character after the backslash of a *simple-escape-sequence* (§6.4.4.4p1). -/
def SimpleEscapeChar (c : Char) : Prop :=
  c ∈ ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v']
/-- The character of a *c-char* that is not an *escape-sequence*. -/
def CPlain (c : Char) : Prop := c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n'
/-- The character of an *s-char* that is not an *escape-sequence*. -/
def SPlain (c : Char) : Prop := c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n'
/-- The prefixes of a character constant (§6.4.4.4p1). -/
def CharPrefix (c : Char) : Prop := c = 'L' ∨ c = 'u' ∨ c = 'U'
/-- The *encoding-prefix*es of one letter that cannot go on to `u8` (§6.4.5p1). -/
def UOrL (c : Char) : Prop := c = 'U' ∨ c = 'L'
/-- The punctuators of one character. -/
def singlePunctuators : List Char :=
  ['[', ']', '(', ')', '{', '}', '.', '&', '*', '+', '-', '~', '!', '/', '%', '<', '>', '^', '|',
   '?', ':', ';', '=', ',', '#']
/-- A non-white-space character that is no one-character token of another kind: by `other_iff`, the
characters of the last kind of preprocessing token.

**DD 6.4p1, 6.4p3** `Behavior.otherCategory`. -/
def OtherChar (c : Char) : Prop :=
  ¬WhiteSpace c ∧ ¬Nondigit c ∧ ¬Digit c ∧ c ∉ singlePunctuators

instance : DecidablePred ExponentChar := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred NonexponentNondigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred SimpleEscapeChar := fun _ => inferInstanceAs (Decidable (_ ∈ _))
instance : DecidablePred CPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred SPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred CharPrefix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred UOrL := fun _ => inferInstanceAs (Decidable (_ ∨ _))
/-- Membership in `singlePunctuators` by comparisons, not by a search of the list. -/
def isSinglePunctuator : Char → Bool
  | '[' | ']' | '(' | ')' | '{' | '}' | '.' | '&' | '*' | '+' | '-' | '~' | '!' | '/' | '%' | '<'
  | '>' | '^' | '|' | '?' | ':' | ';' | '=' | ',' | '#' => true
  | _ => false

theorem isSinglePunctuator_iff (c : Char) :
    isSinglePunctuator c = true ↔ c ∈ singlePunctuators := by
  unfold isSinglePunctuator; split <;> simp_all [singlePunctuators]

instance (c : Char) : Decidable (c ∈ singlePunctuators) :=
  decidable_of_iff _ (isSinglePunctuator_iff c)
instance : DecidablePred OtherChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))

section
open CharSet (maxChar)

instance : CharClass Nondigit where
  ranges := [('_', '_'), ('a', 'z'), ('A', 'Z')]
  mem c h := by unfold Nondigit at h; char_ranges c
instance : CharClass Sign where
  ranges := [('+', '+'), ('-', '-')]
  mem c h := by unfold Sign at h; char_ranges c
instance : CharClass ExponentChar where
  ranges := [('e', 'e'), ('E', 'E'), ('p', 'p'), ('P', 'P')]
  mem c h := by unfold ExponentChar at h; char_ranges c
instance : CharClass NonexponentNondigit where
  ranges := [('_', '_'), ('a', 'd'), ('f', 'o'), ('q', 'z'), ('A', 'D'), ('F', 'O'), ('Q', 'Z')]
  mem c h := by unfold NonexponentNondigit Nondigit ExponentChar at h; char_ranges c
instance : CharClass SimpleEscapeChar where
  ranges := [('\'', '\''), ('"', '"'), ('?', '?'), ('\\', '\\'), ('a', 'b'), ('f', 'f'), ('n', 'n'),
    ('r', 'r'), ('t', 't'), ('v', 'v')]
  mem c h := by
    simp only [SimpleEscapeChar, List.mem_cons, List.not_mem_nil, or_false] at h; char_ranges c
instance : CharClass CPlain where
  ranges := [('\x00', '\t'), ('\x0B', '&'), ('(', '['), (']', maxChar)]
  mem c h := by unfold CPlain at h; char_ranges c
instance : CharClass SPlain where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', '['), (']', maxChar)]
  mem c h := by unfold SPlain at h; char_ranges c
instance : CharClass CharPrefix where
  ranges := [('L', 'L'), ('u', 'u'), ('U', 'U')]
  mem c h := by unfold CharPrefix at h; char_ranges c
instance : CharClass UOrL where
  ranges := [('U', 'U'), ('L', 'L')]
  mem c h := by unfold UOrL at h; char_ranges c
instance : CharClass HChar where
  ranges := [('\x00', '\t'), ('\x0B', '='), ('?', maxChar)]
  mem c h := by unfold HChar at h; char_ranges c
instance : CharClass QChar where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', maxChar)]
  mem c h := by unfold QChar at h; char_ranges c
instance : CharClass OtherChar where
  ranges := [('\x00', '\x08'), ('\x0D', '\x1F'), ('"', '"'), ('$', '$'), ('\'', '\''), ('@', '@'),
    ('\\', '\\'), ('`', '`'), ('\x7F', maxChar)]
  mem c h := by
    simp only [OtherChar, WhiteSpace.iff, Nondigit, Digit, singlePunctuators, List.mem_cons,
      List.not_mem_nil, or_false] at h
    char_ranges c
end

/-- Digits need no escape. -/
theorem ne_of_hex {c} : HexadecimalDigit c → c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n'
  | .digit ⟨h₁, h₂⟩ | .lower ⟨h₁, h₂⟩ | .upper ⟨h₁, h₂⟩ => by
    simp only [Char.le_iff_toNat_le, ne_eq, ← Char.toNat_inj, Char.reduceToNat] at *; omega

theorem cPlain_of_hex {c} (h : HexadecimalDigit c) : CPlain c :=
  match ne_of_hex h with | ⟨h₁, _, h₃, h₄⟩ => ⟨h₁, h₃, h₄⟩

theorem sPlain_of_hex {c} (h : HexadecimalDigit c) : SPlain c :=
  match ne_of_hex h with | ⟨_, h₂, h₃, h₄⟩ => ⟨h₂, h₃, h₄⟩

theorem hex_of_octal {c} (h : OctalDigit c) : HexadecimalDigit c :=
  .digit ⟨h.1, Char.le_trans h.2 (by decide)⟩

theorem nondigit_of_exponent : ∀ {c}, ExponentChar c → Nondigit c
  | _, .inl rfl | _, .inr (.inl rfl) | _, .inr (.inr (.inl rfl)) | _, .inr (.inr (.inr rfl)) =>
    .inr (by decide)

/-- If every range of `f` is a singleton `(x, x)` with `p x = true`, then `p` holds of every member
of `f`. -/
theorem mem_singletons_pred (p : Char → Bool) {f : CharSet} {c : Char}
    (hc : f.Mem c) (h : ∀ r ∈ f, r.1 = r.2 ∧ p r.1 = true := by decide) : p c = true :=
  match hc with
  | ⟨r, hr, h1, h2⟩ =>
    let ⟨heq, hp⟩ := h r hr
    Eq.subst (motive := fun x => p x = true)
      (Char.le_antisymm (Eq.subst (motive := (c ≤ ·)) heq.symm h2) h1).symm hp

namespace PreprocessingToken

/-! ## Universal character names (6.4.3) -/

/-- One hexadecimal digit. -/
abbrev hex := sat HexadecimalDigit

/-- *hex-quad*: four hexadecimal digits (§6.4.3p1). -/
@[inline] def hexQuad : Lexer HexQuad := (hex.seq (hex.seq (hex.seq hex))).subst fun w =>
  { mp h := match w, h with
      | _, ⟨_, _, ⟨a, ha, rfl⟩,
          ⟨_, _, ⟨b, hb, rfl⟩, ⟨_, _, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
        .mk a b c d ha hb hc hd
    mpr h := match w, h with
      | _, .mk a b c d ha hb hc hd =>
        ⟨_, _, ⟨a, ha, rfl⟩,
          ⟨_, _, ⟨b, hb, rfl⟩, ⟨_, _, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩ }

/-- A universal character name after its backslash. -/
@[inline] def ucnTail : Lexer fun w => UniversalCharacterName ('\\' :: w) :=
  (((eq 'u').seq hexQuad).orElse ((eq 'U').seq (hexQuad.seq hexQuad))).subst fun w =>
    { mp h := match w, h with
        | _, .inl ⟨_, q, ⟨_, rfl, rfl⟩, hq, rfl⟩ => .u q hq
        | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨q₁, q₂, h₁, h₂, rfl⟩, rfl⟩ => .U q₁ q₂ h₁ h₂
      mpr h := match w, h with
        | _, .u q hq => .inl ⟨_, q, ⟨_, rfl, rfl⟩, hq, rfl⟩
        | _, .U q₁ q₂ h₁ h₂ => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨q₁, q₂, h₁, h₂, rfl⟩, rfl⟩ }

/-- A universal character name (§6.4.3p1). -/
@[inline] def ucn : Lexer UniversalCharacterName := ((eq '\\').seq ucnTail).subst fun w =>
  { mp h := match w, h with | _, ⟨_, _, ⟨_, rfl, rfl⟩, h, rfl⟩ => h
    mpr h := match w, h with
      | _, .u q hq => ⟨_, _, ⟨_, rfl, rfl⟩, .u q hq, rfl⟩
      | _, .U q₁ q₂ h₁ h₂ => ⟨_, _, ⟨_, rfl, rfl⟩, .U q₁ q₂ h₁ h₂, rfl⟩ }

end PreprocessingToken
