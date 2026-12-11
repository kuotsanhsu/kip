module

public import C17.Impl.IdentNumberLexer
public import C17.Impl.LiteralLexer

@[expose] public section

/-! # Lexing preprocessing tokens (6.4)

The lexers of each kind, put together. Header names meet the rest by longest match. The rest are
told apart by their first character (`nonOtherStep`), which is proved to lex as the longest match
of them all (`nonOtherRunN_eq`); a character that starts none of them is a token of the last kind.
-/

open FiniteStream Lexer

namespace PreprocessingToken

/-! ## Each non-white-space character that cannot be one of the above (6.4) -/

theorem mem_filterMap_singleton {c : Char} {ws : List (List Char)} :
    [c] ∈ ws ↔ c ∈ ws.filterMap fun | [d] => some d | _ => none where
  mp h := List.mem_filterMap.mpr ⟨[c], h, rfl⟩
  mpr h := match List.mem_filterMap.mp h with
    | ⟨[_], hw, e⟩ => Eq.subst (motive := ([·] ∈ ws)) (Option.some.inj e) hw

theorem punctuator_single {c} : Punctuator [c] ↔ c ∈ singlePunctuators :=
  mem_filterMap_singleton.trans (iff_of_eq (congrArg (c ∈ ·) (by decide)))

theorem identifier_single {c} : Identifier [c] ↔ Nondigit c where
  mp h := match identifier_iff.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => Eq.subst (motive := Nondigit) (List.cons.inj e).1.symm hd
    | ⟨_, _, .inr (.u ..), _, e⟩ | ⟨_, _, .inr (.U ..), _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .nondigit [c] (.inl ⟨c, h, rfl⟩)

theorem ppNumber_single {c} : PPNumber [c] ↔ Digit c where
  mp h := match ppNumber_iff.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => Eq.subst (motive := Digit) (List.cons.inj e).1.symm hd
    | ⟨_, _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, rfl⟩, rfl⟩, _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .digit c h

theorem headerName_single {c} : ¬HeaderName [c] := (go · rfl)
where go {w} : HeaderName w → w ≠ [c]
  | .angle s _, e | .quote s _, e =>
    List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _) (List.cons.inj e).2

theorem two_le_length {p q : List Char} {a b c : Char} : p ++ a :: (q ++ [b]) ≠ [c] := fun e => by
  have := congrArg List.length e; simp at this; omega

theorem characterConstant_single {c} : ¬CharacterConstant [c] := (go · rfl)
where go {w} : CharacterConstant w → w ≠ [c] | .mk .. => two_le_length
theorem stringLiteral_single {c} : ¬StringLiteral [c] := (go · rfl)
where go {w} : StringLiteral w → w ≠ [c] | .mk .. => two_le_length

/-- The characters of the last kind of preprocessing token are those of `OtherChar`. -/
theorem other_iff {c} : OtherChar c ↔ ¬WhiteSpace c ∧ ¬HeaderName [c] ∧ ¬Identifier [c] ∧
    ¬PPNumber [c] ∧ ¬CharacterConstant [c] ∧ ¬StringLiteral [c] ∧ ¬Punctuator [c] where
  mp
    | ⟨hw, hn, hd, hp⟩ => ⟨hw, headerName_single, hn ∘ identifier_single.mp,
      hd ∘ ppNumber_single.mp, characterConstant_single, stringLiteral_single,
      hp ∘ punctuator_single.mp⟩
  mpr
    | ⟨hw, _, hi, hn, _, _, hp⟩ =>
      ⟨hw, hi ∘ identifier_single.mpr, hn ∘ ppNumber_single.mpr, hp ∘ punctuator_single.mpr⟩

/-! ## Preprocessing tokens (6.4) -/

/-- Every kind but header names and the last. Identifiers, character constants and string literals
can start alike, as can pp-numbers and punctuators; no two kinds from different groups can. -/
abbrev NonOther (w : List Char) : Prop :=
  (Identifier w ∨ CharacterConstant w ∨ StringLiteral w) ∨ (PPNumber w ∨ Punctuator w)

/-- `NonOther` by longest match: the specification of `nonOtherRunN`. -/
@[inline] abbrev nonOtherSpec : Lexer NonOther :=
  longest (longest ident (longest charConst stringLit)) (longest ppNumber punct)

/-! ### First-character dispatch

Each lexer's `runN` gets a name of its own, so that it specializes to the stream type once. -/

/-- The rest of an identifier from `t`, after its first character. -/
@[specialize] def identTailRunN {ρ : Type} [FiniteStream ρ Char] (t : ρ) (n : Nat) : ρ × Nat :=
  scanSatOr IdentAscii (· == '\\') ucn rfl t n
/-- The rest of a pp-number from `t`, after its first digit. -/
@[specialize] def ppTailRunN {ρ : Type} [FiniteStream ρ Char] (t : ρ) (n : Nat) : ρ × Nat :=
  scanSatOr PpPlain isPpTailExtra ppTailExtra rfl t n
@[specialize] def identRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) := ident.runN s n
@[specialize] def charConstRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) := charConst.runN s n
@[specialize] def stringLitRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) := stringLit.runN s n
@[specialize] def ppNumberRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) := ppNumber.runN s n
@[specialize] def punctRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) := punct.runN s n

/-- `nonOtherSpec` at `s`, where the first character `c`, with `t` after it, decides which lexers
can match: after `u`, `U` and `L`, an identifier, a character constant or a string literal; after
another nondigit, an identifier; after `\`, an identifier that starts with a universal character
name; after a digit, a pp-number; after `.`, a pp-number or a punctuator; after `"`, a string
literal; after `'`, a character constant; after any other character, at most a punctuator, looked
up in the trie from `c`. Identifiers and pp-numbers past their first character run on from `t`,
without reading `c` again. -/
@[specialize] def nonOtherStep {ρ : Type} [FiniteStream ρ Char] (s : ρ) (c : Char) (t : ρ)
    (n : Nat) : Option (ρ × Nat) :=
  if c == 'u' || c == 'U' || c == 'L' then
    pickLonger (some (identTailRunN t (n + 1))) (pickLonger (charConstRunN s n) (stringLitRunN s n))
  else if Nondigit c then some (identTailRunN t (n + 1))
  else if c == '\\' then identRunN s n
  else if Digit c then some (ppTailRunN t (n + 1))
  else if c == '.' then pickLonger (ppNumberRunN s n) (punctRunN s n)
  else if c == '"' then stringLitRunN s n
  else if c == '\'' then charConstRunN s n
  else match punctuatorTrie.next c with | some t' => t'.runN t (n + 1) | none => none

/-- `nonOtherStep` at the first character of `s`. -/
@[specialize] def nonOtherRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  match next? s with | none => none | some (c, t) => nonOtherStep s c t n

/-- After a nondigit, an identifier is the run of its rest. -/
private theorem ident_runN_of_nondigit {ρ : Type} [FiniteStream ρ Char] {s t : ρ} {c : Char}
    {n : Nat} (hnext : next? s = some (c, t)) (hc : Nondigit c) :
    some (identTailRunN t (n + 1)) = ident.runN s n := by
  simp [identTailRunN, ident, identifierNondigit, Lexer.subst, Lexer.seq, Lexer.orElse, Lexer.sat,
    Lexer.starOr, hnext, hc]

/-- After a digit, a pp-number is the run of its rest. -/
private theorem ppNumber_runN_of_digit {ρ : Type} [FiniteStream ρ Char] {s t : ρ} {c : Char}
    {n : Nat} (hnext : next? s = some (c, t)) (hc : Digit c) :
    some (ppTailRunN t (n + 1)) = ppNumber.runN s n := by
  simp [ppTailRunN, ppNumber, ppHead, Lexer.subst, Lexer.seq, Lexer.orElse, Lexer.sat, Lexer.starOr,
    hnext, hc]

/-- The punctuator trie, stepped by the first character, runs as `punct`. -/
private theorem punct_runN_of_next {ρ : Type} [FiniteStream ρ Char] {s t : ρ} {c : Char} {n : Nat}
    (hnext : next? s = some (c, t)) :
    (match punctuatorTrie.next c with | some t' => t'.runN t (n + 1) | none => none) =
      punct.runN s n := by
  change _ = punctuatorTrie.runN s n
  have hacc : punctuatorTrie.accept = false := by decide
  have hne : (punctuatorTrie.next '(').isSome = true := by decide
  cases ht : punctuatorTrie with
  | node a cs =>
    rw [ht] at hacc hne; cases hacc
    cases cs with
    | nil => simp [Trie.next] at hne
    | cons _ _ =>
      symm; simp only [Trie.runN, Trie.next, Bool.cond_false, Option.or_none]
      split
      · next _ _ h => cases Option.some.inj (hnext.symm.trans h); rfl
      · next h => exact nomatch hnext.symm.trans h

/-- An identifier starts with a nondigit or a backslash. -/
private theorem not_mem_ident_first {c : Char} (hnd : ¬Nondigit c) (hbs : c ≠ '\\') :
    ¬ident.first.Mem c := fun hm => by
  have ⟨r, hr, hlo, hhi⟩ := hm
  have hm' : CharSet.Mem [('_', '_'), ('a', 'z'), ('A', 'Z'), ('\\', '\\')] c :=
    ⟨r, (by decide : ∀ r ∈ ident.first, r ∈ [('_', '_'), ('a', 'z'), ('A', 'Z'), ('\\', '\\')])
      r hr, hlo, hhi⟩; simp only [Nondigit, Char.le_iff_toNat_le,
        Char.reduceToNat] at hnd; char_ranges c

/-- A pp-number starts with a digit or `.`. -/
private theorem not_mem_ppNumber_first {c : Char} (hd : ¬Digit c) (hdot : c ≠ '.') :
    ¬ppNumber.first.Mem c := fun hm => by
  have : ppNumber.first = [('0', '9'), ('.', '.')] := by decide
  rw [this] at hm; simp only [Digit, Char.le_iff_toNat_le, Char.reduceToNat] at hd; char_ranges c

/-- **First-character dispatch lexes as the longest match**: `nonOtherRunN` runs as
`nonOtherSpec`. In each case of `nonOtherStep`, the lexers it skips cannot start with `c`. -/
theorem nonOtherRunN_eq {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    nonOtherRunN s n = nonOtherSpec.runN s n := by
  unfold nonOtherRunN nonOtherStep nonOtherSpec longest identRunN charConstRunN stringLitRunN
    ppNumberRunN punctRunN
  cases hnext : next? s with
  | none =>
    simp only [runN_eq_none_of_eof ident rfl hnext, runN_eq_none_of_eof charConst rfl hnext,
      runN_eq_none_of_eof stringLit rfl hnext, runN_eq_none_of_eof ppNumber rfl hnext,
      runN_eq_none_of_eof punct rfl hnext, pickLonger_none_left]
  | some ct =>
    rcases ct with ⟨c, t⟩; dsimp only
    have no {L} (f : Lexer L) (hn : f.nullable = false) (h : ¬f.first.Mem c) : f.runN s n = none :=
      runN_eq_none_of_not_first f hn hnext h
    have disj {L} (f : Lexer L) {p} [CharClass p] (h : p c)
        (hd : (CharClass.ranges p).Disjoint f.first := by decide) :
        ¬f.first.Mem c := CharSet.Disjoint.elim hd (CharClass.mem _ h)
    if h1 : (c == 'u' || c == 'U' || c == 'L') = true then
      have hnd : Nondigit c := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h1; rcases h1 with (rfl | rfl) | rfl <;> decide
      simp only [h1, ↓reduceIte, ident_runN_of_nondigit hnext hnd,
        no ppNumber rfl (disj ppNumber hnd), no punct rfl (disj punct hnd), pickLonger_none_right]
    else if h2 : Nondigit c then
      have hcc : ¬charConst.first.Mem c := fun hm => by
        have := mem_singletons_pred (fun c => c == 'L' || c == 'u' || c == 'U' || c == '\'') hm
        have hq : c ≠ '\'' := fun e => absurd (Eq.subst (motive := Nondigit) e h2) (by decide)
        simp_all
      have hsl : ¬stringLit.first.Mem c := fun hm => by
        have := mem_singletons_pred (fun c => c == 'u' || c == 'U' || c == 'L' || c == '"') hm
        have hq : c ≠ '"' := fun e => absurd (Eq.subst (motive := Nondigit) e h2) (by decide)
        simp_all
      simp only [h1, h2, ↓reduceIte, ident_runN_of_nondigit hnext h2,
        no charConst rfl hcc, no stringLit rfl hsl, no ppNumber rfl (disj ppNumber h2),
        no punct rfl (disj punct h2), Bool.false_eq_true, pickLonger_none_right]
    else if h3 : (c == '\\') = true then
      obtain rfl : c = '\\' := beq_iff_eq.mp h3
      simp only [h1, h2, h3, ↓reduceIte, no charConst rfl (by decide), no stringLit rfl (by decide),
        no ppNumber rfl (by decide), no punct rfl (by decide), Bool.false_eq_true,
        pickLonger_none_right]
    else if h4 : Digit c then
      simp only [h1, h2, h3, h4, ↓reduceIte, ppNumber_runN_of_digit hnext h4,
        no ident rfl (disj ident h4), no charConst rfl (disj charConst h4),
        no stringLit rfl (disj stringLit h4), no punct rfl (disj punct h4), Bool.false_eq_true,
        ↓reduceIte, pickLonger_none_left, pickLonger_none_right]
    else if h5 : (c == '.') = true then
      obtain rfl : c = '.' := beq_iff_eq.mp h5
      simp only [h1, h2, h3, h4, h5, ↓reduceIte, no ident rfl (by decide),
        no charConst rfl (by decide), no stringLit rfl (by decide), Bool.false_eq_true, ↓reduceIte,
        pickLonger_none_left]
    else if h6 : (c == '"') = true then
      obtain rfl : c = '"' := beq_iff_eq.mp h6
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, no ident rfl (by decide),
        no charConst rfl (by decide), no ppNumber rfl (by decide), no punct rfl (by decide),
        Bool.false_eq_true, pickLonger_none_left, pickLonger_none_right]
    else if h7 : (c == '\'') = true then
      obtain rfl : c = '\'' := beq_iff_eq.mp h7
      simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, no ident rfl (by decide),
        no stringLit rfl (by decide), no ppNumber rfl (by decide), no punct rfl (by decide),
        Bool.false_eq_true, pickLonger_none_left, pickLonger_none_right]
    else
      have hcc : ¬charConst.first.Mem c := fun hm => by
        have := mem_singletons_pred (fun c => c == 'L' || c == 'u' || c == 'U' ||
          c == '\'') hm; simp_all
      have hsl : ¬stringLit.first.Mem c := fun hm => by
        have := mem_singletons_pred (fun c => c == 'u' || c == 'U' || c == 'L' ||
          c == '"') hm; simp_all
      simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, punct_runN_of_next hnext,
        no ident rfl (not_mem_ident_first h2 (bne_iff_ne.mp (by simpa using h3))),
        no charConst rfl hcc, no stringLit rfl hsl,
        no ppNumber rfl (not_mem_ppNumber_first h4 (bne_iff_ne.mp (by simpa using h5))),
        Bool.false_eq_true, ↓reduceIte, pickLonger_none_left]

/-- `nonOtherSpec`, run by first-character dispatch. -/
@[inline] def nonOther : Lexer NonOther :=
  nonOtherSpec.refineRunN nonOtherRunN nonOtherRunN_eq

theorem lang_false {w} : (orFallback nonOther OtherChar).Lang w ↔ PreprocessingToken false w where
  mp h := match w, h with
    | _, .inl (.inl (.inl h)) => .identifier _ h
    | _, .inl (.inl (.inr (.inl h))) => .character_constant _ h
    | _, .inl (.inl (.inr (.inr h))) => .string_literal _ h
    | _, .inl (.inr (.inl h)) => .pp_number _ h
    | _, .inl (.inr (.inr h)) => .punctuator _ h
    | _, .inr ⟨c, h, rfl⟩ => match other_iff.mp h with
      | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇
  mpr h := match w, h with
    | _, .identifier _ h => .inl (.inl (.inl h))
    | _, .character_constant _ h => .inl (.inl (.inr (.inl h)))
    | _, .string_literal _ h => .inl (.inl (.inr (.inr h)))
    | _, .pp_number _ h => .inl (.inr (.inl h))
    | _, .punctuator _ h => .inl (.inr (.inr h))
    | _, .other c h₁ h₂ h₃ h₄ h₅ h₆ h₇ => .inr ⟨c, other_iff.mpr ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, rfl⟩

/-- The tokens other than header names: `nonOther`, or else one `OtherChar`. -/
@[inline] def lexNoHeader : Lexer (PreprocessingToken false) :=
  (orFallback nonOther OtherChar).subst fun _ => lang_false

theorem lang_true {w} : (longest headerName lexNoHeader).Lang w ↔ PreprocessingToken true w where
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
@[inline] def lexHeader : Lexer (PreprocessingToken true) :=
  (longest headerName lexNoHeader).subst fun _ => lang_true

/-- The verified lexer for preprocessing tokens, recognizing header names if `header`. -/
@[inline] def lex : (header : Bool) → Lexer (PreprocessingToken header)
  | false => lexNoHeader
  | true => lexHeader

variable {ρ : Type} [FiniteStream ρ Char]

/-- The next preprocessing token at `origin`: "the longest sequence of characters that could
constitute a preprocessing token" (§6.4p4), by `Lexeme.take_offset` and `Lexeme.le_offset`. -/
@[specialize] def lexeme? (header : Bool) (origin : ρ) :
    Option (Lexeme (PreprocessingToken header) origin) :=
  -- Each branch names its lexer, so that its `runN` specializes to `ρ`.
  match header with | false => lexNoHeader.lexeme? origin | true => lexHeader.lexeme? origin

theorem lexeme?_eq (header : Bool) (origin : ρ) :
    lexeme? header origin = (lex header).lexeme? origin := by
  cases header <;> rfl

/-- `lexHeader.lexeme?`, kept a call: header names are rare, and the scanner's loop that calls this
stays small without a copy of `lexHeader` inside it. -/
@[noinline, specialize] def lexHeaderCold (origin : ρ) :
    Option (Lexeme (PreprocessingToken true) origin) :=
  lexHeader.lexeme? origin

/-- Past its first character `c`, `lexNoHeader` is `nonOtherStep`, or else `c` alone. -/
theorem lexNoHeader_runN_eq (origin : ρ) (c : Char) (t : ρ)
    (hnext : next? origin = some (c, t)) :
    lexNoHeader.runN origin 0 =
      (match nonOtherStep origin c t 0 with
        | some r => some r
        | none => if OtherChar c then some (t, 1) else none) := by
  simp only [lexNoHeader, Lexer.subst, Lexer.orFallback, nonOther, nonOtherRunN, Lexer.sat,
    hnext]; rfl

/-- `lexeme?` for a caller that has read the first character, `c`, with `t` after it. Without
header names, it goes straight to `nonOtherStep`. -/
@[specialize] def lexemeFrom? (header : Bool) (origin : ρ) (c : Char) (t : ρ)
    (hnext : next? origin = some (c, t)) : Option (Lexeme (PreprocessingToken header) origin) :=
  match header with
  | false =>
    match h : (match nonOtherStep origin c t 0 with
        | some r => some r
        | none => if OtherChar c then some (t, 1) else none) with
    | none => none
    | some (u, m) =>
      have hr : lexNoHeader.runN origin 0 = some (u, m) :=
        (lexNoHeader_runN_eq origin c t hnext).trans h
      let ⟨_, hle, hdrop, heq⟩ := lexNoHeader.steps origin 0 hr
      some ⟨⟨u, m, by simpa using hle, by simpa using hdrop, by simpa using heq⟩,
        Eq.subst
          (motive := fun o =>
            MaxMunch (PreprocessingToken false) (toList origin) (o.map fun p => toList p.1))
          hr (lexNoHeader.munch origin 0)⟩
  | true => lexHeaderCold origin

theorem lexemeFrom?_eq (header : Bool) (origin : ρ) (c : Char) (t : ρ)
    (hnext : next? origin = some (c, t)) :
    lexemeFrom? header origin c t hnext = lexeme? header origin := by
  cases header with
  | true => rfl
  | false =>
    simp only [lexemeFrom?, lexeme?, Lexer.lexeme?]
    have hrun := lexNoHeader_runN_eq origin c t hnext
    split <;> split
    · next h1 _ _ h2 => exact nomatch (hrun.trans h1).symm.trans h2
    · rfl
    · exact congrArg some (Subsingleton.elim _ _)
    · next _ _ h1 h2 => exact nomatch (hrun.trans h1).symm.trans h2

/-- Whether all of `s` is a preprocessing token. Instances call this rather than `lex.accepts`
because the compiler does not specialize inside an instance body. -/
@[specialize] def accepts (header : Bool) (s : ρ) : Bool :=
  match header with | false => lexNoHeader.accepts s | true => lexHeader.accepts s

theorem accepts_eq (header : Bool) (s : ρ) : accepts header s = (lex header).accepts s := by
  cases header <;> rfl

end PreprocessingToken

/-! ## Decision procedures -/

open PreprocessingToken in
instance {ρ} [FiniteStream ρ Char] (header) (s : ρ) :
    Decidable (PreprocessingToken header (toList s)) :=
  decidable_of_iff (accepts header s)
    (Eq.subst (motive := (· = true ↔ _)) (accepts_eq header s).symm ((lex header).accepts_iff s))

open PreprocessingToken in
instance (header) : DecidablePred (PreprocessingToken header) :=
  fun w => inferInstanceAs (Decidable (PreprocessingToken header (toList w)))
