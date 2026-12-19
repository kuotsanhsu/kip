module

public import C17.Decidable.PreprocessingToken
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

/-! # Lexing preprocessing tokens (6.4): character classes and universal character names

Each kind of preprocessing token gets a lexer, built from combinators, with a proof that it lexes
the language of the grammar. Where the grammar's choices overlap (an identifier `L` against a
character constant `L'x'`, the punctuator `.` against the pp-number `.5`), the longer match wins;
elsewhere the first character decides.

The lexers take four modules. This one has the character classes they share and universal
character names; `IdentNumberLexer` has identifiers, pp-numbers, punctuators and header names;
`LiteralLexer` has character constants and string literals; `PreprocessingTokenLexer` puts them
together. -/

/-! ## Character classes -/

/-- The letters of *pp-number* `e` *sign* and its kin (§6.4.8p1). -/
@[expose]
public
def ExponentChar (c : Char) : Prop := c = 'e' ∨ c = 'E' ∨ c = 'p' ∨ c = 'P'
/-- A *nondigit* that cannot start `e` *sign* and its kin. -/
@[expose]
public
def NonexponentNondigit (c : Char) : Prop := Nondigit c ∧ ¬ExponentChar c
/-- The characters after the backslash of a *simple-escape-sequence* (§6.4.4.4p1). -/
@[expose]
public
def simpleEscapeChars : List Char := ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v']
/-- The character after the backslash of a *simple-escape-sequence*. -/
@[expose]
public
def SimpleEscapeChar (c : Char) : Prop := c ∈ simpleEscapeChars
/-- The character of a *c-char* that is not an *escape-sequence*. -/
@[expose]
public
def CPlain (c : Char) : Prop := c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n'
/-- The character of an *s-char* that is not an *escape-sequence*. -/
@[expose]
public
def SPlain (c : Char) : Prop := c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n'
/-- The prefixes of a character constant (§6.4.4.4p1). -/
@[expose]
public
def CharPrefix (c : Char) : Prop := c = 'L' ∨ c = 'u' ∨ c = 'U'
/-- The *encoding-prefix*es of one letter that cannot go on to `u8` (§6.4.5p1). -/
@[expose]
public
def UOrL (c : Char) : Prop := c = 'U' ∨ c = 'L'
/-- The punctuators of one character. -/
@[expose]
public
def singlePunctuators : List Char :=
  ['[', ']', '(', ')', '{', '}', '.', '&', '*', '+', '-', '~', '!', '/', '%', '<', '>', '^', '|',
   '?', ':', ';', '=', ',', '#']
/-- A non-white-space character that is no one-character token of another kind: by `other_iff`, the
characters of the last kind of preprocessing token.

**DD 6.4p1, 6.4p3** `Behavior.otherCategory`. -/
@[expose]
public
def OtherChar (c : Char) : Prop :=
  ¬WhiteSpace c ∧ ¬Nondigit c ∧ ¬Digit c ∧ c ∉ singlePunctuators

public
instance : DecidablePred ExponentChar := fun _ => inferInstanceAs (Decidable (_ ∨ _))
public
instance : DecidablePred NonexponentNondigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred SimpleEscapeChar := fun _ => inferInstanceAs (Decidable (_ ∈ _))
public
instance : DecidablePred CPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred SPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred CharPrefix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
public
instance : DecidablePred UOrL := fun _ => inferInstanceAs (Decidable (_ ∨ _))

public
instance : CharClass Nondigit where
  ranges := [('_', '_'), ('a', 'z'), ('A', 'Z')]
  mem c h := by char_ranges c [Nondigit]
public
instance : CharClass Sign where
  ranges := [('+', '+'), ('-', '-')]
  mem c h := by char_ranges c [Sign]
public
instance : CharClass ExponentChar where
  ranges := [('e', 'e'), ('E', 'E'), ('p', 'p'), ('P', 'P')]
  mem c h := by char_ranges c [ExponentChar]
public
instance : CharClass NonexponentNondigit where
  ranges := [('_', '_'), ('a', 'd'), ('f', 'o'), ('q', 'z'), ('A', 'D'), ('F', 'O'), ('Q', 'Z')]
  mem c h := by char_ranges c [NonexponentNondigit, Nondigit, ExponentChar]
public
instance : CharClass SimpleEscapeChar where
  ranges := [('\'', '\''), ('"', '"'), ('?', '?'), ('\\', '\\'), ('a', 'b'), ('f', 'f'), ('n', 'n'),
    ('r', 'r'), ('t', 't'), ('v', 'v')]
  mem c h := (by decide +kernel : ∀ d ∈ simpleEscapeChars, CharSet.Mem _ d) c h
public
instance : CharClass CPlain where
  ranges := [('\x00', '\t'), ('\x0B', '&'), ('(', '['), (']', CharSet.maxChar)]
  mem c h := by char_ranges c [CPlain]
public
instance : CharClass SPlain where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', '['), (']', CharSet.maxChar)]
  mem c h := by char_ranges c [SPlain]
public
instance : CharClass CharPrefix where
  ranges := [('L', 'L'), ('u', 'u'), ('U', 'U')]
  mem c h := by char_ranges c [CharPrefix]
public
instance : CharClass UOrL where
  ranges := [('U', 'U'), ('L', 'L')]
  mem c h := by char_ranges c [UOrL]
public
instance : CharClass HChar where
  ranges := [('\x00', '\t'), ('\x0B', '='), ('?', CharSet.maxChar)]
  mem c h := by char_ranges c [HChar]
public
instance : CharClass QChar where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', CharSet.maxChar)]
  mem c h := by char_ranges c [QChar]
/-- The ranges of `OtherChar`, the non-ASCII characters first. -/
@[expose]
public
def OtherChar.ranges : CharSet :=
  [('\x7F', CharSet.maxChar), ('\x00', '\x08'), ('\x0D', '\x1F'), ('"', '"'), ('$', '$'),
    ('\'', '\''), ('@', '@'), ('\\', '\\'), ('`', '`')]

/-- `OtherChar` is exactly its ranges, so it is decided by them: below 128 character by character,
above by arithmetic on code points. -/
public
theorem OtherChar.iff_mem {c} : OtherChar c ↔ OtherChar.ranges.Mem c :=
  if h : c.toNat < 128 then
    Eq.subst (motive := fun d => OtherChar d ↔ OtherChar.ranges.Mem d) (Char.ofNat_toNat c)
      ((by decide +kernel : ∀ n : Fin 128, (¬WhiteSpace (Char.ofNat n) ∧ ¬Nondigit (Char.ofNat n) ∧
        ¬Digit (Char.ofNat n) ∧ Char.ofNat n ∉ singlePunctuators) ↔
          OtherChar.ranges.Mem (Char.ofNat n)) ⟨c.toNat, h⟩)
  else by
    char_ranges c [OtherChar, OtherChar.ranges, WhiteSpace.iff, Nondigit, Digit, singlePunctuators,
      List.mem_cons, List.not_mem_nil]

public
instance : DecidablePred OtherChar := fun _ => decidable_of_iff' _ OtherChar.iff_mem
public
instance : CharClass OtherChar := ⟨OtherChar.ranges, fun _ => OtherChar.iff_mem.mp⟩

/-- Digits need no escape. -/
public
theorem HexadecimalDigit.cPlain {c} (h : HexadecimalDigit c) : CPlain c :=
  ⟨CharClass.ne h, CharClass.ne h, CharClass.ne h⟩

public
theorem HexadecimalDigit.sPlain {c} (h : HexadecimalDigit c) : SPlain c :=
  ⟨CharClass.ne h, CharClass.ne h, CharClass.ne h⟩

public
theorem OctalDigit.hexadecimal {c} (h : OctalDigit c) : HexadecimalDigit c :=
  .digit ⟨h.1, Char.le_trans h.2 (by decide)⟩

public
theorem ExponentChar.nondigit : ∀ {c}, ExponentChar c → Nondigit c
  | _, .inl rfl | _, .inr $ .inl rfl | _, .inr $ .inr $ .inl rfl | _, .inr $ .inr $ .inr rfl =>
    .inr (by decide)

namespace FiniteStream.Lexer

/-! ## Universal character names (6.4.3) -/

/-- One hexadecimal digit. -/
public
abbrev hexadecimalDigit := sat HexadecimalDigit

/-- *hex-quad*: four hexadecimal digits (§6.4.3p1). -/
@[expose, inline]
public
def hexQuad : Lexer HexQuad :=
  (hexadecimalDigit.seq (hexadecimalDigit.seq (hexadecimalDigit.seq hexadecimalDigit))).subst
    fun w =>
  { mp h := match w, h with
      | _, ⟨_, _, ⟨a, ha, rfl⟩,
          ⟨_, _, ⟨b, hb, rfl⟩, ⟨_, _, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
        .mk a b c d ha hb hc hd
    mpr h := match w, h with
      | _, .mk a b c d ha hb hc hd =>
        ⟨_, _, ⟨a, ha, rfl⟩,
          ⟨_, _, ⟨b, hb, rfl⟩, ⟨_, _, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩ }

/-- A universal character name after its backslash. -/
@[expose, inline]
public
def universalCharacterName.tail : Lexer fun w => UniversalCharacterName ('\\' :: w) :=
  (((eq 'u').seq hexQuad).orElse ((eq 'U').seq (hexQuad.seq hexQuad))).subst fun w =>
    { mp h := match w, h with
        | _, .inl ⟨_, q, ⟨_, rfl, rfl⟩, hq, rfl⟩ => .u q hq
        | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨q₁, q₂, h₁, h₂, rfl⟩, rfl⟩ => .U q₁ q₂ h₁ h₂
      mpr h := match w, h with
        | _, .u q hq => .inl ⟨_, q, ⟨_, rfl, rfl⟩, hq, rfl⟩
        | _, .U q₁ q₂ h₁ h₂ => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨q₁, q₂, h₁, h₂, rfl⟩, rfl⟩ }

/-- A universal character name (§6.4.3p1). -/
@[expose, inline]
public
def universalCharacterName : Lexer UniversalCharacterName :=
  ((eq '\\').seq universalCharacterName.tail).subst fun w =>
  { mp h := match w, h with | _, ⟨_, _, ⟨_, rfl, rfl⟩, h, rfl⟩ => h
    mpr h := match w, h with
      | _, .u q hq => ⟨_, _, ⟨_, rfl, rfl⟩, .u q hq, rfl⟩
      | _, .U q₁ q₂ h₁ h₂ => ⟨_, _, ⟨_, rfl, rfl⟩, .U q₁ q₂ h₁ h₂, rfl⟩ }

/-- `universalCharacterName.runN`, named so that it specializes once per stream type for every
lexer that reads universal character names. -/
@[expose, specialize]
public
def universalCharacterNameRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  universalCharacterName.runN s n

end FiniteStream.Lexer
