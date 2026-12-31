module

public import C17.Impl.TokenAutomaton

/-! # Lexing preprocessing tokens (6.4)

Header names meet the rest by longest match. The rest are read by one automaton (`Token.automaton`),
which reads the words of them all (`Token.lang_iff`), so that no character is read once per kind; a
character that starts none of them is a token of the last kind. -/

namespace FiniteStream.Lexer

/-- The trie of the punctuators, built once. -/
@[expose, inline]
public
def punctuator.trie : _root_.Trie := .ofList punctuatorWords

/-- Punctuators, by the trie. Its words are spelled in characters, so that `decide` reads its first
characters without decoding strings. -/
@[expose, inline]
public
def punctuator : Lexer Punctuator :=
  (oneOf punctuatorWords punctuator.trie).subst fun _ => Punctuator.iff_mem.symm

/-- Header names (6.4.7), in either form. -/
@[expose, inline]
public
def headerName : Lexer HeaderName :=
  (((eq '<').seq ((plus HChar).seq (eq '>'))).orElse ((eq '"').seq ((plus QChar).seq (eq '"')))).subst fun w => {
    mp h := match w, h with
      | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ => .angle s (Plus.single_iff.mpr hs)
      | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ => .quote s (Plus.single_iff.mpr hs)
    mpr
      | .angle _ hs => .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, Plus.single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
      | .quote _ hs => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, Plus.single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  }

end FiniteStream.Lexer

/-! ## Each non-white-space character that cannot be one of the above (6.4) -/

theorem mem_filterMap_singleton {c : Char} {ws : List (List Char)} :
    [c] ∈ ws ↔ c ∈ ws.filterMap fun | [d] => some d | _ => none where
  mp h := List.mem_filterMap.mpr ⟨[c], h, rfl⟩
  mpr h := match List.mem_filterMap.mp h with
    | ⟨[_], hw, e⟩ => Eq.subst (motive := ([·] ∈ ws)) (Option.some.inj e) hw

public
theorem Punctuator.singleton_iff {c} : Punctuator [c] ↔ c ∈ singlePunctuators :=
  mem_filterMap_singleton.trans (iff_of_eq (congrArg (c ∈ ·) (by decide +kernel)))

public
theorem Identifier.singleton_iff {c} : Identifier [c] ↔ Nondigit c where
  mp h := match iff_concat.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => Eq.subst (motive := Nondigit) (List.cons.inj e).1.symm hd
    | ⟨_, _, .inr (.u ..), _, e⟩ | ⟨_, _, .inr (.U ..), _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .nondigit [c] (.inl ⟨c, h, rfl⟩)

public
theorem PPNumber.singleton_iff {c} : PPNumber [c] ↔ Digit c where
  mp h := match h.head with | ⟨_, rfl, .inl h⟩ => h
  mpr h := .digit c h

theorem HeaderName.not_singleton {c} : ¬HeaderName [c] := (go · rfl)
where go {w} : HeaderName w → w ≠ [c]
  | .angle s _, e | .quote s _, e =>
    List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _) (List.cons.inj e).2

/-- Two characters around a middle are no one character. -/
theorem append_cons_append_ne_singleton {p q : List Char} {a b c : Char} :
    p ++ a :: (q ++ [b]) ≠ [c] :=
  match p with
  | [] | _ :: _ => fun e => nomatch (List.append_eq_nil_iff.mp (List.cons.inj e).2).2

theorem CharacterConstant.not_singleton {c} : ¬CharacterConstant [c] := (go · rfl)
where go {w} : CharacterConstant w → w ≠ [c] | .mk .. => append_cons_append_ne_singleton

theorem StringLiteral.not_singleton {c} : ¬StringLiteral [c] := (go · rfl)
where go {w} : StringLiteral w → w ≠ [c] | .mk .. => append_cons_append_ne_singleton

/-- The characters of the last kind of preprocessing token are those of `OtherChar`. -/
public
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

/-- A `Token.Word` past its first character `c`, with `t` after it. -/
@[expose, specialize]
public
def step {ρ : Type} [FiniteStream ρ Char] (n : Nat) (c : Char) (t : ρ) : Option (ρ × Nat) :=
  Token.step .start c >>= (Token.automaton.runN · t (n + 1))

/-- Every kind but header names and the last, by the automaton. -/
@[expose, inline]
public
def nonOther : Lexer Token.Word where
  runN s n := next? s >>= (step n).uncurry
  munch s n := (Token.run s n).munch
  steps s n := (Token.run s n).steps
  nullable := false
  first := CharSet.univ
  follow := CharSet.univ
  nullable_ok := Token.lang_iff.mpr
  first_ok _ := CharSet.mem_univ _
  follow_ok _ _ _ _ _ := CharSet.mem_univ _

public
theorem lang_false {w} : (orFallback nonOther OtherChar).Lang w ↔ PreprocessingToken false w where
  mp
    | .inl $ .inl $ .inl h        => .identifier         w h
    | .inl $ .inl $ .inr $ .inl h => .character_constant w h
    | .inl $ .inl $ .inr $ .inr h => .string_literal     w h
    | .inl $ .inr $ .inl h        => .pp_number          w h
    | .inl $ .inr $ .inr h        => .punctuator         w h
    | .inr $ ⟨c, h, e⟩            => e.symm.subst $ .other c $ OtherChar.iff.mp h
  mpr
    | .identifier         _ h => .inl $ .inl $ .inl h
    | .character_constant _ h => .inl $ .inl $ .inr $ .inl h
    | .string_literal     _ h => .inl $ .inl $ .inr $ .inr h
    | .pp_number          _ h => .inl $ .inr $ .inl h
    | .punctuator         _ h => .inl $ .inr $ .inr h
    | .other              c h => .inr ⟨c, OtherChar.iff.mpr h, rfl⟩

/-- The tokens other than header names: `nonOther`, or else one `OtherChar`. -/
@[expose, inline]
public
def withoutHeader : Lexer (PreprocessingToken false) :=
  (orFallback nonOther OtherChar).subst fun _ => lang_false

public
theorem lang_true {w} : (longest headerName withoutHeader).Lang w ↔ PreprocessingToken true w where
  mp
    | .inl h                         => .header_name        w h rfl
    | .inr $ .identifier         w h => .identifier         w h
    | .inr $ .pp_number          w h => .pp_number          w h
    | .inr $ .character_constant w h => .character_constant w h
    | .inr $ .string_literal     w h => .string_literal     w h
    | .inr $ .punctuator         w h => .punctuator         w h
    | .inr $ .other              c h => .other              c h
  mpr
    | .header_name      _ h _ => .inl h
    | .identifier         w h => .inr $ .identifier w h
    | .pp_number          w h => .inr $ .pp_number w h
    | .character_constant w h => .inr $ .character_constant w h
    | .string_literal     w h => .inr $ .string_literal w h
    | .punctuator         w h => .inr $ .punctuator w h
    | .other              c h => .inr $ .other c h

/-- Header names and the other tokens, by longest match.

**DD 6.4p4** `Behavior.longestOverHeader`: `"a\"b"` is a string literal, though `"a\"` is a
header name. -/
@[expose, inline]
public
def withHeader : Lexer (PreprocessingToken true) :=
  (longest headerName withoutHeader).subst fun _ => lang_true

end FiniteStream.Lexer.preprocessingToken

/-- The verified lexer for preprocessing tokens, recognizing header names if `header`. -/
@[expose, inline]
public
def FiniteStream.Lexer.preprocessingToken : ∀ header, Lexer (PreprocessingToken header)
  | false => preprocessingToken.withoutHeader
  | true => preprocessingToken.withHeader

namespace FiniteStream.Lexer.preprocessingToken

variable {ρ : Type} [FiniteStream ρ Char] (header : Bool) (origin : ρ) (c : Char) (t : ρ)

/-- The next preprocessing token at `origin`: "the longest sequence of characters that could
constitute a preprocessing token" (§6.4p4), by `Lexeme.take_offset` and `Lexeme.le_offset`. -/
@[specialize]
public
def lexeme? : Option (Lexeme (PreprocessingToken header) origin) :=
  -- Each branch names its lexer, so that its `runN` specializes to `ρ`.
  match header with | false => withoutHeader.lexeme? origin | true => withHeader.lexeme? origin

public
theorem lexeme?_eq : lexeme? header origin = (preprocessingToken header).lexeme? origin :=
  header.rec rfl rfl

/-- `withHeader.lexeme?`, kept a call: header names are rare, and the scanner's loop that calls
this stays small without a copy of `withHeader` inside it. -/
@[expose, noinline, specialize]
public
def withHeaderCold : Option (Lexeme (PreprocessingToken true) origin) :=
  withHeader.lexeme? origin

/-- Past its first character `c`, `withoutHeader` is `step`, or else `c` alone. -/
public
theorem withoutHeader_runN_eq : next? origin = some (c, t) →
    withoutHeader.runN origin 0 = (step 0 c t <|> if OtherChar c then some (t, 1) else none) :=
  congrArg fun o : Option (Char × ρ) =>
    (o >>= (step 0).uncurry) <|>
    (o >>= fun (c, t) => if OtherChar c then some (t, 1) else none)

/-- `lexeme?` for a caller that has read the first character, `c`, with `t` after it. Without
header names, it goes straight to `step`. -/
@[expose, specialize]
public
def lexemeFrom? (hnext : next? origin = some (c, t)) :
    Option (Lexeme (PreprocessingToken header) origin) :=
  match header with
  | false => withoutHeader.lexemeOf origin _ (withoutHeader_runN_eq origin c t hnext)
  | true => withHeaderCold origin

public
theorem lexemeFrom?_eq (hnext : next? origin = some (c, t)) :
    lexemeFrom? header origin c t hnext = lexeme? header origin :=
  match header with
  | false => withoutHeader.lexemeOf_eq _ _
  | true => rfl

end FiniteStream.Lexer.preprocessingToken

namespace PreprocessingToken

open FiniteStream.Lexer (preprocessingToken)

public
theorem not_nil {header : Bool} : ¬PreprocessingToken header [] :=
  (preprocessingToken header).not_nil (header.rec rfl rfl)

/-! ## Decision procedures -/

variable {ρ : Type} [FiniteStream ρ Char]

/-- Whether all of `s` is a preprocessing token. Instances call this rather than
`(preprocessingToken header).accepts` because the compiler does not specialize inside an instance
body. -/
@[expose, specialize]
public
def accepts (header : Bool) (s : ρ) : Bool :=
  match header with
  | false => preprocessingToken.withoutHeader.accepts s
  | true => preprocessingToken.withHeader.accepts s

variable (header : Bool) (s : ρ)

public
theorem accepts_eq : (FiniteStream.Lexer.preprocessingToken header).accepts s = accepts header s :=
  header.rec rfl rfl

public
instance : Decidable (PreprocessingToken header (FiniteStream.toList s)) :=
  decidable_of_iff (accepts header s)
  $ (accepts_eq header s).subst (motive := (· = true ↔ _))
  $ (preprocessingToken header).accepts_iff s

public
instance : DecidablePred (PreprocessingToken header) :=
  fun w => inferInstanceAs $ Decidable $ PreprocessingToken header $ FiniteStream.toList w

end PreprocessingToken
