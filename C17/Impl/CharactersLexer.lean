module

public import C17.Decidable.Characters
public import C17.Impl.CharSet

@[expose] public section

/-! # Character classes, for lexers -/

instance : CharClass WhiteSpace where
  ranges := [('\t', '\x0C'), (' ', ' ')]
  mem
    | _, .space => ⟨_, .tail _ (.head []), by decide⟩
    | _, .horizontalTab | _, .newLine | _, .verticalTab | _, .formFeed => ⟨_, .head _, by decide⟩
instance : CharClass Digit where
  ranges := [('0', '9')]
  mem _ h := ⟨_, .head [], h⟩
instance : CharClass OctalDigit where
  ranges := [('0', '7')]
  mem _ h := ⟨_, .head [], h⟩
instance : CharClass HexadecimalDigit where
  ranges := [('0', '9'), ('a', 'f'), ('A', 'F')]
  mem
    | _, .digit h => ⟨_, .head _, h⟩
    | _, .lower h => ⟨_, .tail _ (.head _), h⟩
    | _, .upper h => ⟨_, .tail _ (.tail _ (.head [])), h⟩
