module

public import C17.Decidable.PreprocessingToken
public import C17.Theory.Grammar

/-! # Facts about preprocessing tokens -/

namespace HeaderName

public
theorem not_singleton {c} : ¬HeaderName [c] := (go · rfl)
where go {w} : HeaderName w → w ≠ [c]
  | .angle s _, e | .quote s _, e =>
    List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _) (List.cons.inj e).right

public
theorem not_start {a w} (h : a ≠ '<') (h' : a ≠ '"') : ¬HeaderName (a :: w)
  | .angle .. => h rfl
  | .quote .. => h' rfl

/-- A header name in quotes ends at the next `"`. -/
public
theorem quote_stop {w c x} : ¬HeaderName ('"' :: (w ++ ['"']) ++ c :: x) := (go · rfl)
where go {u} : HeaderName u → u ≠ '"' :: (w ++ ['"']) ++ c :: x
  | .angle .., e => absurd (List.cons.inj e).left (by decide)
  | .quote s hs, e =>
    have : s = w ++ '"' :: (c :: x).dropLast := by simpa using congrArg List.dropLast (List.cons.inj e).right
    have hs := Star.single_iff.mp ((Plus.iff_star' nofun).mp hs).left
    (hs '"' $ this ▸ List.mem_append_right w (.head _)).right rfl

end HeaderName

/-- `punctuators` as words, spelled in characters: from a string, the kernel would decode UTF-8 again
in every proof by `decide`. -/
@[expose]
public
def punctuatorWords : List (List Char) := [
  ['['], [']'], ['('], [')'], ['{'], ['}'], ['.'], ['-', '>'],
  ['+', '+'], ['-', '-'], ['&'], ['*'], ['+'], ['-'], ['~'], ['!'],
  ['/'], ['%'], ['<', '<'], ['>', '>'], ['<'], ['>'], ['<', '='], ['>', '='], ['=', '='],
  ['!', '='], ['^'], ['|'], ['&', '&'], ['|', '|'],
  ['?'], [':'], [';'], ['.', '.', '.'],
  ['='], ['*', '='], ['/', '='], ['%', '='], ['+', '='], ['-', '='], ['<', '<', '='],
  ['>', '>', '='], ['&', '='], ['^', '='], ['|', '='],
  [','], ['#'], ['#', '#'],
  ['<', ':'], [':', '>'], ['<', '%'], ['%', '>'], ['%', ':'], ['%', ':', '%', ':']
]

theorem punctuators_toList : punctuators.map String.toList = punctuatorWords := by decide +kernel

public
theorem Punctuator.iff_mem {w} : Punctuator w ↔ w ∈ punctuatorWords :=
  iff_of_eq (congrArg (w ∈ ·) punctuators_toList)

/-- Neither a plain character nor an escape sequence is empty. -/
public
theorem EscapeSequence.not_nil {P : Char → Prop} : ¬(Single P [] ∨ EscapeSequence [])
  | .inr $ .simple _ ⟨_, _, e⟩ => nomatch e
  | .inr $ .hex _ h => hex h rfl
where hex {w} : HexadecimalEscapeSequence w → w ≠ []
  | .head .., e => nomatch e
  | .tail .., e => nomatch (List.append_eq_nil_iff.mp e).right
