module

public import C17.Impl.IdentNumberLexer
public import C17.Impl.LiteralLexer

@[expose] public section

/-! # Lexing preprocessing tokens (6.4)

The lexers of each kind, put together. Header names meet the rest by longest match. The rest are
told apart by their first character (`preprocessingToken.step`), which is proved to lex as the
longest match of them all (`preprocessingToken.nonOtherRunN_eq`); a character that starts none of
them is a token of the last kind. -/

/-! ## Each non-white-space character that cannot be one of the above (6.4) -/

private theorem mem_filterMap_singleton {c : Char} {ws : List (List Char)} :
    [c] ∈ ws ↔ c ∈ ws.filterMap fun | [d] => some d | _ => none where
  mp h := List.mem_filterMap.mpr ⟨[c], h, rfl⟩
  mpr h := match List.mem_filterMap.mp h with
    | ⟨[_], hw, e⟩ => Eq.subst (motive := ([·] ∈ ws)) (Option.some.inj e) hw

theorem Punctuator.singleton_iff {c} : Punctuator [c] ↔ c ∈ singlePunctuators :=
  mem_filterMap_singleton.trans (iff_of_eq (congrArg (c ∈ ·) (by decide +kernel)))

theorem Identifier.singleton_iff {c} : Identifier [c] ↔ Nondigit c where
  mp h := match iff_concat.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => Eq.subst (motive := Nondigit) (List.cons.inj e).1.symm hd
    | ⟨_, _, .inr (.u ..), _, e⟩ | ⟨_, _, .inr (.U ..), _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .nondigit [c] (.inl ⟨c, h, rfl⟩)

theorem PPNumber.singleton_iff {c} : PPNumber [c] ↔ Digit c where
  mp h := match FiniteStream.Lexer.ppNumber.iff_concat.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => Eq.subst (motive := Digit) (List.cons.inj e).1.symm hd
    | ⟨_, _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, rfl⟩, rfl⟩, _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .digit c h

theorem HeaderName.not_singleton {c} : ¬HeaderName [c] := (go · rfl)
where go {w} : HeaderName w → w ≠ [c]
  | .angle s _, e | .quote s _, e =>
    List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _) (List.cons.inj e).2

/-- Two characters around a middle are no one character. -/
private theorem append_cons_append_ne_singleton {p q : List Char} {a b c : Char} :
    p ++ a :: (q ++ [b]) ≠ [c] :=
  match p with
  | [] | _ :: _ => fun e => nomatch (List.append_eq_nil_iff.mp (List.cons.inj e).2).2

theorem CharacterConstant.not_singleton {c} : ¬CharacterConstant [c] := (go · rfl)
where go {w} : CharacterConstant w → w ≠ [c] | .mk .. => append_cons_append_ne_singleton
theorem StringLiteral.not_singleton {c} : ¬StringLiteral [c] := (go · rfl)
where go {w} : StringLiteral w → w ≠ [c] | .mk .. => append_cons_append_ne_singleton

/-- The characters of the last kind of preprocessing token are those of `OtherChar`. -/
theorem OtherChar.iff {c} : OtherChar c ↔ ¬WhiteSpace c ∧ ¬HeaderName [c] ∧ ¬Identifier [c] ∧
    ¬PPNumber [c] ∧ ¬CharacterConstant [c] ∧ ¬StringLiteral [c] ∧ ¬Punctuator [c] where
  mp
    | ⟨hw, hn, hd, hp⟩ => ⟨hw, HeaderName.not_singleton, hn ∘ Identifier.singleton_iff.mp,
      hd ∘ PPNumber.singleton_iff.mp, CharacterConstant.not_singleton,
      StringLiteral.not_singleton, hp ∘ Punctuator.singleton_iff.mp⟩
  mpr
    | ⟨hw, _, hi, hn, _, _, hp⟩ => ⟨hw, hi ∘ Identifier.singleton_iff.mpr,
      hn ∘ PPNumber.singleton_iff.mpr, hp ∘ Punctuator.singleton_iff.mpr⟩

/-! ## Preprocessing tokens (6.4) -/

namespace FiniteStream.Lexer.preprocessingToken

/-- Every kind but header names and the last. Identifiers, character constants and string literals
can start alike, as can pp-numbers and punctuators; no two kinds from different groups can. -/
abbrev NonOther (w : List Char) : Prop :=
  (Identifier w ∨ CharacterConstant w ∨ StringLiteral w) ∨ (PPNumber w ∨ Punctuator w)

/-- `NonOther` by longest match: the specification of `nonOtherRunN`. -/
@[inline] abbrev nonOtherSpec : Lexer NonOther :=
  longest (longest identifier (longest characterConstant stringLiteral))
    (longest ppNumber punctuator)

/-! ### First-character dispatch

Each lexer's `runN` gets a name of its own, so that it specializes to the stream type once. -/

variable {ρ : Type} [FiniteStream ρ Char]

/-- The rest of an identifier from `t`, after its first character. -/
@[specialize] def identifierTail (t : ρ) (n : Nat) : ρ × Nat :=
  scanSatOr identifier.Ascii (· == '\\') (universalCharacterNameRunN · ·)
    ⟨_, rfl, fun _ _ => rfl⟩ t n
/-- The rest of a pp-number from `t`, after its first digit. -/
@[specialize] def ppNumberTail (t : ρ) (n : Nat) : ρ × Nat :=
  scanSatOr ppNumber.Plain ppNumber.isExtra (ppNumber.extraRunN · ·) ⟨_, rfl, fun _ _ => rfl⟩ t n
@[specialize] def identifierRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := identifier.runN s n
@[specialize] def characterConstantRunN (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  characterConstant.runN s n
@[specialize] def stringLiteralRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := stringLiteral.runN s n
@[specialize] def ppNumberRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := ppNumber.runN s n
@[specialize] def punctuatorRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := punctuator.runN s n

/-- `nonOtherSpec` at `s`, where the first character `c`, with `t` after it, decides which lexers
can match: after `u`, `U` and `L`, an identifier, a character constant or a string literal; after
another nondigit, an identifier; after `\`, an identifier that starts with a universal character
name; after a digit, a pp-number; after `.`, a pp-number or a punctuator; after `"`, a string
literal; after `'`, a character constant; after any other character, at most a punctuator, looked
up in the trie from `c`. Identifiers and pp-numbers past their first character run on from `t`,
without reading `c` again. -/
@[specialize] def step (s : ρ) (c : Char) (t : ρ) (n : Nat) : Option (ρ × Nat) :=
  if c == 'u' || c == 'U' || c == 'L' then
    pickLonger (some (identifierTail t (n + 1)))
      (pickLonger (characterConstantRunN s n) (stringLiteralRunN s n))
  else if Nondigit c then some (identifierTail t (n + 1))
  else if c == '\\' then identifierRunN s n
  else if Digit c then some (ppNumberTail t (n + 1))
  else if c == '.' then pickLonger (ppNumberRunN s n) (punctuatorRunN s n)
  else if c == '"' then stringLiteralRunN s n
  else if c == '\'' then characterConstantRunN s n
  else (punctuator.trie.next c).bind fun t' => Trie.runN t' t (n + 1)

/-- `step` at the first character of `s`. -/
@[specialize] def nonOtherRunN (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  match next? s with | none => none | some (c, t) => step s c t n

/-- After a nondigit, an identifier is the run of its rest. -/
private theorem identifier_runN {s t : ρ} {c : Char} {n : Nat} (hnext : next? s = some (c, t))
    (hc : Nondigit c) : some (identifierTail t (n + 1)) = identifier.runN s n := by
  simp [identifierTail, identifier, identifierNondigit, subst, seq, orElse, sat, starOr, hnext, hc]

/-- After a digit, a pp-number is the run of its rest. -/
private theorem ppNumber_runN {s t : ρ} {c : Char} {n : Nat} (hnext : next? s = some (c, t))
    (hc : Digit c) : some (ppNumberTail t (n + 1)) = ppNumber.runN s n := by
  simp [ppNumberTail, ppNumber, ppNumber.head, subst, seq, orElse, sat, starOr, hnext, hc]

/-- An identifier starts with a nondigit or a backslash. -/
private theorem not_mem_identifier_first {c : Char} (hnd : ¬Nondigit c) (hbs : c ≠ '\\') :
    ¬identifier.first.Mem c := fun hm =>
  have : CharSet.Mem [('_', '_'), ('a', 'z'), ('A', 'Z'), ('\\', '\\')] c :=
    Eq.subst (motive := (CharSet.Mem · c)) (by decide : identifier.first = _) hm
  by char_ranges c [Nondigit]

/-- A pp-number starts with a digit or `.`. -/
private theorem not_mem_ppNumber_first {c : Char} (hd : ¬Digit c) (hdot : c ≠ '.') :
    ¬ppNumber.first.Mem c := fun hm =>
  have : CharSet.Mem [('0', '9'), ('.', '.')] c :=
    Eq.subst (motive := (CharSet.Mem · c)) (by decide : ppNumber.first = _) hm
  by char_ranges c [Digit]

/-- Of four characters that `c` may be, the fourth, when it is none of the first three. -/
theorem beq_fourth {c a b d q : Char} (h : (c == a || c == b || c == d || c == q) = true)
    (h3 : (c == a || c == b || c == d) = false) : (c == q) = true :=
  Eq.subst (motive := fun x => (x || c == q) = true) h3 h

/-- **First-character dispatch lexes as the longest match**: `nonOtherRunN` runs as
`nonOtherSpec`. In each case of `step`, the lexers it skips cannot start with `c`. -/
theorem nonOtherRunN_eq (s : ρ) (n : Nat) : nonOtherRunN s n = nonOtherSpec.runN s n :=
  show (match next? s with | none => none | some (c, t) => step s c t n) =
      nonOtherSpec.runN s n from
  match hnext : next? s with
  | none => by
    simp only [longest, runN_eq_none_of_eof identifier rfl hnext,
      runN_eq_none_of_eof characterConstant rfl hnext, runN_eq_none_of_eof stringLiteral rfl hnext,
      runN_eq_none_of_eof ppNumber rfl hnext, runN_eq_none_of_eof punctuator rfl hnext,
      pickLonger_none_left]
  | some (c, t) =>
    have no {L} (f : Lexer L) (hn : f.nullable = false) (h : ¬f.first.Mem c) : f.runN s n = none :=
      runN_eq_none_of_not_first f hn hnext h
    have disj {L} (f : Lexer L) {p} [CharClass p] (h : p c)
        (hd : (CharClass.ranges p).Disjoint f.first := by decide +kernel) : ¬f.first.Mem c :=
      CharSet.Disjoint.elim hd (CharClass.mem _ h)
    have disjEq {L} (f : Lexer L) {d : Char} (h : c = d)
        (hd : CharSet.Disjoint [(d, d)] f.first := by decide +kernel) : ¬f.first.Mem c :=
      disj f (p := (· = d)) h hd
    if h1 : (c == 'u' || c == 'U' || c == 'L') = true then
      have hnd : Nondigit c := (by decide : ∀ d ∈ ['u', 'U', 'L'], Nondigit d) c
        (by simpa [or_assoc] using h1)
      by simp only [step, longest, characterConstantRunN, stringLiteralRunN, h1, ↓reduceIte,
        identifier_runN hnext hnd, no ppNumber rfl (disj ppNumber hnd),
        no punctuator rfl (disj punctuator hnd), pickLonger_none_right]
    else if h2 : Nondigit c then
      have hcc : ¬characterConstant.first.Mem c := fun hm =>
        have hq : c ≠ '\'' := fun e => absurd (Eq.subst (motive := Nondigit) e h2) (by decide)
        hq (eq_of_beq (beq_fourth (hm.singletons fun c => c == 'u' || c == 'U' || c == 'L' ||
          c == '\'') (Bool.eq_false_of_ne_true h1)))
      have hsl : ¬stringLiteral.first.Mem c := fun hm =>
        have hq : c ≠ '"' := fun e => absurd (Eq.subst (motive := Nondigit) e h2) (by decide)
        hq (eq_of_beq (beq_fourth (hm.singletons fun c => c == 'u' || c == 'U' || c == 'L' ||
          c == '"') (Bool.eq_false_of_ne_true h1)))
      by simp only [step, longest, h1, h2, ↓reduceIte, identifier_runN hnext h2,
        no characterConstant rfl hcc, no stringLiteral rfl hsl, no ppNumber rfl (disj ppNumber h2),
        no punctuator rfl (disj punctuator h2), Bool.false_eq_true, pickLonger_none_right]
    else if h3 : (c == '\\') = true then
      have hc := eq_of_beq h3
      by simp only [step, longest, identifierRunN, h1, h2, h3, ↓reduceIte,
        no characterConstant rfl (disjEq characterConstant hc),
        no stringLiteral rfl (disjEq stringLiteral hc), no ppNumber rfl (disjEq ppNumber hc),
        no punctuator rfl (disjEq punctuator hc), Bool.false_eq_true, pickLonger_none_right]
    else if h4 : Digit c then
      by simp only [step, longest, h1, h2, h3, h4, ↓reduceIte, ppNumber_runN hnext h4,
        no identifier rfl (disj identifier h4),
        no characterConstant rfl (disj characterConstant h4),
        no stringLiteral rfl (disj stringLiteral h4), no punctuator rfl (disj punctuator h4),
        Bool.false_eq_true, pickLonger_none_left, pickLonger_none_right]
    else if h5 : (c == '.') = true then
      have hc := eq_of_beq h5
      by simp only [step, longest, ppNumberRunN, punctuatorRunN, h1, h2, h3, h4, h5, ↓reduceIte,
        no identifier rfl (disjEq identifier hc),
        no characterConstant rfl (disjEq characterConstant hc),
        no stringLiteral rfl (disjEq stringLiteral hc), Bool.false_eq_true, pickLonger_none_left]
    else if h6 : (c == '"') = true then
      have hc := eq_of_beq h6
      by simp only [step, longest, stringLiteralRunN, h1, h2, h3, h4, h5, h6, ↓reduceIte,
        no identifier rfl (disjEq identifier hc),
        no characterConstant rfl (disjEq characterConstant hc),
        no ppNumber rfl (disjEq ppNumber hc), no punctuator rfl (disjEq punctuator hc),
        Bool.false_eq_true, pickLonger_none_left, pickLonger_none_right]
    else if h7 : (c == '\'') = true then
      have hc := eq_of_beq h7
      by simp only [step, longest, characterConstantRunN, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte,
        no identifier rfl (disjEq identifier hc), no stringLiteral rfl (disjEq stringLiteral hc),
        no ppNumber rfl (disjEq ppNumber hc), no punctuator rfl (disjEq punctuator hc),
        Bool.false_eq_true, pickLonger_none_left, pickLonger_none_right]
    else
      have hcc : ¬characterConstant.first.Mem c := fun hm =>
        h7 (beq_fourth (hm.singletons fun c => c == 'u' || c == 'U' || c == 'L' || c == '\'')
          (Bool.eq_false_of_ne_true h1))
      have hsl : ¬stringLiteral.first.Mem c := fun hm =>
        h6 (beq_fourth (hm.singletons fun c => c == 'u' || c == 'U' || c == 'L' || c == '"')
          (Bool.eq_false_of_ne_true h1))
      have hpunct : (punctuator.trie.next c).bind (fun t' => Trie.runN t' t (n + 1)) =
          punctuator.runN s n := (Trie.runN_of_next? (by decide) hnext).symm
      by simp only [step, longest, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, hpunct,
        no identifier rfl (not_mem_identifier_first h2 fun e => h3 (beq_iff_eq.mpr e)),
        no characterConstant rfl hcc, no stringLiteral rfl hsl,
        no ppNumber rfl (not_mem_ppNumber_first h4 fun e => h5 (beq_iff_eq.mpr e)),
        Bool.false_eq_true, pickLonger_none_left]

/-- `nonOtherSpec`, run by first-character dispatch. -/
@[inline] def nonOther : Lexer NonOther := nonOtherSpec.refineRunN nonOtherRunN nonOtherRunN_eq

theorem lang_false {w} : (orFallback nonOther OtherChar).Lang w ↔ PreprocessingToken false w where
  mp h := match w, h with
    | _, .inl (.inl (.inl h)) => .identifier _ h
    | _, .inl (.inl (.inr (.inl h))) => .character_constant _ h
    | _, .inl (.inl (.inr (.inr h))) => .string_literal _ h
    | _, .inl (.inr (.inl h)) => .pp_number _ h
    | _, .inl (.inr (.inr h)) => .punctuator _ h
    | _, .inr ⟨c, h, rfl⟩ => match OtherChar.iff.mp h with
      | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇
  mpr h := match w, h with
    | _, .identifier _ h => .inl (.inl (.inl h))
    | _, .character_constant _ h => .inl (.inl (.inr (.inl h)))
    | _, .string_literal _ h => .inl (.inl (.inr (.inr h)))
    | _, .pp_number _ h => .inl (.inr (.inl h))
    | _, .punctuator _ h => .inl (.inr (.inr h))
    | _, .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      .inr ⟨c, OtherChar.iff.mpr ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, rfl⟩

/-- The tokens other than header names: `nonOther`, or else one `OtherChar`. -/
@[inline] def withoutHeader : Lexer (PreprocessingToken false) :=
  (orFallback nonOther OtherChar).subst fun _ => lang_false

theorem lang_true {w} : (longest headerName withoutHeader).Lang w ↔ PreprocessingToken true w where
  mp h := match w, h with
    | _, .inl h => .header_name _ rfl h
    | _, .inr (.identifier _ h) => .identifier _ h
    | _, .inr (.pp_number _ h) => .pp_number _ h
    | _, .inr (.character_constant _ h) => .character_constant _ h
    | _, .inr (.string_literal _ h) => .string_literal _ h
    | _, .inr (.punctuator _ h) => .punctuator _ h
    | _, .inr (.other c h₁ h₂ h₃ h₄ h₅ h₆ h₇) => .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇
  mpr h := match w, h with
    | _, .header_name _ _ h => .inl h
    | _, .identifier _ h => .inr (.identifier _ h)
    | _, .pp_number _ h => .inr (.pp_number _ h)
    | _, .character_constant _ h => .inr (.character_constant _ h)
    | _, .string_literal _ h => .inr (.string_literal _ h)
    | _, .punctuator _ h => .inr (.punctuator _ h)
    | _, .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇ => .inr (.other c h₁ h₂ h₃ h₄ h₅ h₆ h₇)

/-- Header names and the other tokens, by longest match.

**DD 6.4p4** `Behavior.longestOverHeader`: `"a\"b"` is a string literal, though `"a\"` is a
header name. -/
@[inline] def withHeader : Lexer (PreprocessingToken true) :=
  (longest headerName withoutHeader).subst fun _ => lang_true

end FiniteStream.Lexer.preprocessingToken

/-- The verified lexer for preprocessing tokens, recognizing header names if `header`. -/
@[inline] def FiniteStream.Lexer.preprocessingToken :
    (header : Bool) → Lexer (PreprocessingToken header)
  | false => preprocessingToken.withoutHeader
  | true => preprocessingToken.withHeader

namespace FiniteStream.Lexer.preprocessingToken

variable {ρ : Type} [FiniteStream ρ Char]

/-- The next preprocessing token at `origin`: "the longest sequence of characters that could
constitute a preprocessing token" (§6.4p4), by `Lexeme.take_offset` and `Lexeme.le_offset`. -/
@[specialize] def lexeme? (header : Bool) (origin : ρ) :
    Option (Lexeme (PreprocessingToken header) origin) :=
  -- Each branch names its lexer, so that its `runN` specializes to `ρ`.
  match header with | false => withoutHeader.lexeme? origin | true => withHeader.lexeme? origin

theorem lexeme?_eq (header : Bool) (origin : ρ) :
    lexeme? header origin = (preprocessingToken header).lexeme? origin :=
  match header with | false | true => rfl

/-- `withHeader.lexeme?`, kept a call: header names are rare, and the scanner's loop that calls
this stays small without a copy of `withHeader` inside it. -/
@[noinline, specialize] def withHeaderCold (origin : ρ) :
    Option (Lexeme (PreprocessingToken true) origin) :=
  withHeader.lexeme? origin

/-- Past its first character `c`, `withoutHeader` is `step`, or else `c` alone. -/
theorem withoutHeader_runN_eq (origin : ρ) (c : Char) (t : ρ)
    (hnext : next? origin = some (c, t)) :
    withoutHeader.runN origin 0 =
      (step origin c t 0 <|> if OtherChar c then some (t, 1) else none) := by
  simp only [withoutHeader, subst, orFallback, nonOther, nonOtherRunN, sat, hnext, Nat.zero_add]

/-- `lexeme?` for a caller that has read the first character, `c`, with `t` after it. Without
header names, it goes straight to `step`. -/
@[specialize] def lexemeFrom? (header : Bool) (origin : ρ) (c : Char) (t : ρ)
    (hnext : next? origin = some (c, t)) : Option (Lexeme (PreprocessingToken header) origin) :=
  match header with
  | false => withoutHeader.lexemeOf origin _ (withoutHeader_runN_eq origin c t hnext)
  | true => withHeaderCold origin

theorem lexemeFrom?_eq (header : Bool) (origin : ρ) (c : Char) (t : ρ)
    (hnext : next? origin = some (c, t)) :
    lexemeFrom? header origin c t hnext = lexeme? header origin :=
  match header with
  | false => withoutHeader.lexemeOf_eq origin _ _
  | true => rfl

end FiniteStream.Lexer.preprocessingToken

theorem PreprocessingToken.not_nil {header : Bool} : ¬PreprocessingToken header [] :=
  match header with
  | false => (FiniteStream.Lexer.preprocessingToken false).not_nil rfl
  | true => (FiniteStream.Lexer.preprocessingToken true).not_nil rfl

/-! ## Decision procedures -/

section
variable {ρ : Type} [FiniteStream ρ Char]

/-- Whether all of `s` is a preprocessing token. Instances call this rather than
`(preprocessingToken header).accepts` because the compiler does not specialize inside an instance
body. -/
@[specialize] def PreprocessingToken.accepts (header : Bool) (s : ρ) : Bool :=
  match header with
  | false => FiniteStream.Lexer.preprocessingToken.withoutHeader.accepts s
  | true => FiniteStream.Lexer.preprocessingToken.withHeader.accepts s

theorem PreprocessingToken.accepts_eq (header : Bool) (s : ρ) :
    accepts header s = (FiniteStream.Lexer.preprocessingToken header).accepts s :=
  match header with | false | true => rfl

instance (header) (s : ρ) : Decidable (PreprocessingToken header (FiniteStream.toList s)) :=
  decidable_of_iff (PreprocessingToken.accepts header s)
    (Eq.subst (motive := (· = true ↔ _)) (PreprocessingToken.accepts_eq header s).symm
      ((FiniteStream.Lexer.preprocessingToken header).accepts_iff s))

instance (header) : DecidablePred (PreprocessingToken header) :=
  fun w => inferInstanceAs (Decidable (PreprocessingToken header (FiniteStream.toList w)))

end
