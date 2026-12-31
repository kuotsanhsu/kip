module

public import C17.Decidable.PreprocessingToken
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

/-! # Character classes of preprocessing tokens (6.4) -/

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
def singlePunctuators : List Char := [
  '[', ']', '(', ')', '{', '}', '.', '&', '*', '+', '-', '~', '!', '/', '%', '<', '>', '^', '|',
  '?', ':', ';', '=', ',', '#'
]

/-- A non-white-space character that is no one-character token of another kind: by `other_iff`, the
characters of the last kind of preprocessing token.

**DD 6.4p1, 6.4p3** `Behavior.otherCategory`. -/
@[expose]
public
def OtherChar (c : Char) : Prop := ¬WhiteSpace c ∧ ¬Nondigit c ∧ ¬Digit c ∧ c ∉ singlePunctuators

public section

@[inline]
instance : DecidablePred ExponentChar := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred NonexponentNondigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred SimpleEscapeChar := fun _ => inferInstanceAs (Decidable (_ ∈ _))
@[inline]
instance : DecidablePred CPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
@[inline]
instance : DecidablePred SPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred CharPrefix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred UOrL := fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance : CharClass Nondigit where
  ranges := [('_', '_'), ('a', 'z'), ('A', 'Z')]
  mem
    | _, .inl rfl => by decide
    | _, .inr (.inl h) => ⟨_, .tail _ (.head _), h⟩
    | _, .inr (.inr h) => ⟨_, .tail _ (.tail _ (.head [])), h⟩

instance : CharClass Sign := .two '+' '-'

instance : CharClass ExponentChar where
  ranges := [('e', 'e'), ('E', 'E'), ('p', 'p'), ('P', 'P')]
  mem | _, .inl rfl | _, .inr (.inl rfl) | _, .inr (.inr (.inl rfl)) | _, .inr (.inr (.inr rfl)) => by decide

instance : CharClass NonexponentNondigit where
  ranges := [('_', '_'), ('a', 'd'), ('f', 'o'), ('q', 'z'), ('A', 'D'), ('F', 'O'), ('Q', 'Z')]
  mem c h := by char_ranges c [NonexponentNondigit, Nondigit, ExponentChar]

instance : CharClass SimpleEscapeChar where
  ranges := [('\'', '\''), ('"', '"'), ('?', '?'), ('\\', '\\'), ('a', 'b'), ('f', 'f'), ('n', 'n'),
    ('r', 'r'), ('t', 't'), ('v', 'v')]
  mem c h := (by decide +kernel : ∀ d ∈ simpleEscapeChars, CharSet.Mem _ d) c h

instance : CharClass CPlain where
  ranges := [('\x00', '\t'), ('\x0B', '&'), ('(', '['), (']', Char.maxValue)]
  mem c h := by char_ranges c [CPlain]

instance : CharClass SPlain where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', '['), (']', Char.maxValue)]
  mem c h := by char_ranges c [SPlain]

instance : CharClass CharPrefix where
  ranges := [('L', 'L'), ('u', 'u'), ('U', 'U')]
  mem | _, .inl rfl | _, .inr (.inl rfl) | _, .inr (.inr rfl) => by decide

instance : CharClass UOrL := .two 'U' 'L'

instance : CharClass HChar where
  ranges := [('\x00', '\t'), ('\x0B', '='), ('?', Char.maxValue)]
  mem c h := by char_ranges c [HChar]

instance : CharClass QChar where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', Char.maxValue)]
  mem c h := by char_ranges c [QChar]

end

/-- The ranges of `OtherChar`, the non-ASCII characters first. -/
@[expose]
public
def OtherChar.ranges : CharSet :=
  [('\x7F', Char.maxValue), ('\x00', '\x08'), ('\x0D', '\x1F'), ('"', '"'), ('$', '$'),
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
    char_ranges c [OtherChar, OtherChar.ranges, WhiteSpace.iff, Nondigit, Digit, singlePunctuators]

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
