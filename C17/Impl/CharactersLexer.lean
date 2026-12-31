module

public import C17.Decidable.Characters
public import C17.Impl.CharSet
public import C17.Impl.PPTokenBase

/-! # Character classes, for lexers -/

public
instance : CharClass WhiteSpace where
  ranges := [('\t', '\x0C'), (' ', ' ')]
  mem
    | _, .space => ⟨_, .tail _ (.head []), by decide⟩
    | _, .horizontalTab | _, .newLine | _, .verticalTab | _, .formFeed => ⟨_, .head _, by decide⟩
public
instance : CharClass Digit where
  ranges := [('0', '9')]
  mem _ h := ⟨_, .head [], h⟩
public
instance : CharClass OctalDigit where
  ranges := [('0', '7')]
  mem _ h := ⟨_, .head [], h⟩
public
instance : CharClass HexadecimalDigit where
  ranges := [('0', '9'), ('a', 'f'), ('A', 'F')]
  mem
    | _, .digit h => ⟨_, .head _, h⟩
    | _, .lower h => ⟨_, .tail _ (.head _), h⟩
    | _, .upper h => ⟨_, .tail _ (.tail _ (.head [])), h⟩

/-! ## Classes of preprocessing tokens (6.4) -/

public section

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
