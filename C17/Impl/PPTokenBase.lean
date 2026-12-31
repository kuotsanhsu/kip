module

public import C17.Decidable.PreprocessingToken
public import C17.Impl.CharactersLexer
public import C17.Theory.PreprocessingToken

/-! # Character classes of preprocessing tokens (6.4) -/

/-- The letters of *pp-number* `e` *sign* and its kin (§6.4.8p1). -/
@[expose]
public
def ExponentChar (c : Char) : Prop := c = 'e' ∨ c = 'E' ∨ c = 'p' ∨ c = 'P'

/-- The character after the backslash of a *simple-escape-sequence* (§6.4.4.4p1). -/
@[expose]
public
def SimpleEscapeChar (c : Char) : Prop := c ∈ ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v']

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

public section

@[inline]
instance : DecidablePred ExponentChar := fun _ => inferInstanceAs (Decidable (_ ∨ _))
/-- By comparisons: `List.elem` would walk a list in memory for each escape sequence. -/
@[inline]
instance : DecidablePred SimpleEscapeChar := fun c =>
  decidable_of_iff (c = '\'' ∨ c = '"' ∨ c = '?' ∨ c = '\\' ∨ c = 'a' ∨ c = 'b' ∨ c = 'f' ∨ c = 'n' ∨ c = 'r' ∨ c = 't' ∨ c = 'v')
    (by simp [SimpleEscapeChar])
@[inline]
instance : DecidablePred CPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
@[inline]
instance : DecidablePred SPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance : CharClass Nondigit where
  ranges := [('_', '_'), ('a', 'z'), ('A', 'Z')]
  mem
    | _, .inl rfl => by decide
    | _, .inr $ .inl h => ⟨_, .tail _ (.head _), h⟩
    | _, .inr $ .inr h => ⟨_, .tail _ (.tail _ (.head [])), h⟩

instance : CharClass CPlain where
  ranges := [('\x00', '\t'), ('\x0B', '&'), ('(', '['), (']', Char.maxValue)]
  mem c h := by char_ranges c [CPlain]

instance : CharClass SPlain where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', '['), (']', Char.maxValue)]
  mem c h := by char_ranges c [SPlain]

instance : CharClass HChar where
  ranges := [('\x00', '\t'), ('\x0B', '='), ('?', Char.maxValue)]
  mem c h := by char_ranges c [HChar]

instance : CharClass QChar where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', Char.maxValue)]
  mem c h := by char_ranges c [QChar]

instance : DecidablePred NonWhiteSpace := fun _ => inferInstanceAs (Decidable (¬_))
instance : CharClass NonWhiteSpace := .any _

end

/-- Digits need no escape. -/
public
theorem HexadecimalDigit.cPlain {c} (h : HexadecimalDigit c) : CPlain c :=
  ⟨CharClass.ne h, CharClass.ne h, CharClass.ne h⟩

public
theorem HexadecimalDigit.sPlain {c} (h : HexadecimalDigit c) : SPlain c :=
  ⟨CharClass.ne h, CharClass.ne h, CharClass.ne h⟩

public
theorem OctalDigit.hexadecimal {c} (h : OctalDigit c) : HexadecimalDigit c :=
  .digit ⟨h.left, Char.le_trans h.right (by decide)⟩

public
theorem ExponentChar.nondigit : ∀ {c}, ExponentChar c → Nondigit c
  | _, .inl rfl | _, .inr $ .inl rfl | _, .inr $ .inr $ .inl rfl | _, .inr $ .inr $ .inr rfl =>
    .inr (by decide)
