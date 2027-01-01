module

public import C17.Decidable.PreprocessingToken
public import C17.Theory.Grammar

/-! # Facts about preprocessing tokens -/

public
theorem HexQuad.iff : ∀ {w}, HexQuad w ↔ (∀ y ∈ w, HexadecimalDigit y) ∧ w.length = 4
  | [a, b, c, d] => {
    mp | .mk _ _ _ _ ha hb hc hd => by simp [*]
    mpr h := .mk a b c d (h.left a $ by simp) (h.left b $ by simp) (h.left c $ by simp) (h.left d $ by simp)
  }
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => ⟨nofun, nofun⟩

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

/-- `punctuators` as words, spelled in characters: from a string, the kernel would decode UTF-8
again in every proof by `decide`. -/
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

/-! ## Preprocessing tokens (6.4p1) -/

/-- Every kind of preprocessing token but header names and the last. -/
public
abbrev Token.Word (w : List Char) : Prop :=
  Identifier w ∨ PPNumber w ∨ CharacterConstant w ∨ StringLiteral w ∨ Punctuator w

namespace PreprocessingToken

theorem of_word {header w} : Token.Word w → PreprocessingToken header w
  | .inl h                      => .identifier         w h
  | .inr $ .inl h               => .pp_number          w h
  | .inr $ .inr $ .inl h        => .character_constant w h
  | .inr $ .inr $ .inr $ .inl h => .string_literal     w h
  | .inr $ .inr $ .inr $ .inr h => .punctuator         w h

/-- Every non-white-space character is a preprocessing token on its own. -/
public
theorem single {header c} (hc : ¬WhiteSpace c) : PreprocessingToken header [c] :=
  (Classical.em (Token.Word [c])).elim of_word fun h => .other c
    ⟨hc, HeaderName.not_singleton, h ∘ .inl, h ∘ .inr ∘ .inl, h ∘ .inr ∘ .inr ∘ .inl,
      h ∘ .inr ∘ .inr ∘ .inr ∘ .inl, h ∘ .inr ∘ .inr ∘ .inr ∘ .inr⟩

public
theorem iff_word {header w} :
    PreprocessingToken header w ↔ (header ∧ HeaderName w) ∨ Token.Word w ∨ Single (¬WhiteSpace ·) w where
  mp
    | .header_name        _ h hb   => .inl ⟨hb, h⟩
    | .identifier         _ h      => .inr $ .inl $ .inl h
    | .pp_number          _ h      => .inr $ .inl $ .inr $ .inl h
    | .character_constant _ h      => .inr $ .inl $ .inr $ .inr $ .inl h
    | .string_literal     _ h      => .inr $ .inl $ .inr $ .inr $ .inr $ .inl h
    | .punctuator         _ h      => .inr $ .inl $ .inr $ .inr $ .inr $ .inr h
    | .other              c ⟨h, _⟩ => .inr $ .inr ⟨c, h, rfl⟩
  mpr
    | .inl ⟨hb, h⟩          => .header_name w h hb
    | .inr $ .inl h         => of_word h
    | .inr $ .inr ⟨_, h, e⟩ => e ▸ single h

end PreprocessingToken
