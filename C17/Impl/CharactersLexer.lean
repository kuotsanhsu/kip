module

public import C17.Decidable.Characters
public import C17.Impl.CharSet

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
