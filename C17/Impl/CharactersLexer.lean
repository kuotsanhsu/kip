import C17.Spec.Characters
import C17.Impl.CharSet

/-! # Character classes, for lexers -/

instance : CharClass WhiteSpace where
  ranges := [('\t', '\x0C'), (' ', ' ')]
  mem c h := by unfold WhiteSpace at h; char_ranges c
instance : CharClass Digit where
  ranges := [('0', '9')]
  mem _ h := ⟨_, .head [], h⟩
instance : CharClass OctalDigit where
  ranges := [('0', '7')]
  mem _ h := ⟨_, .head [], h⟩
instance : CharClass HexadecimalDigit where
  ranges := [('0', '9'), ('a', 'f'), ('A', 'F')]
  mem
    | _, .inl h => ⟨_, .head _, h⟩
    | _, .inr (.inl h) => ⟨_, .tail _ (.head _), h⟩
    | _, .inr (.inr h) => ⟨_, .tail _ (.tail _ (.head [])), h⟩
