module

public import C17.Decidable.PreprocessingToken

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

/-- **DD 6.4p1, 6.4p3** `Behavior.otherCategory`: where no longer token starts, a non-white-space
character is a token of one character, of the last kind if of no other. -/
public
abbrev NonWhiteSpace (c : Char) : Prop := ¬WhiteSpace c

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

instance : DecidablePred NonWhiteSpace := fun _ => inferInstanceAs (Decidable (¬_))

end
