module

public import C17.Impl.TokenAutomaton

/-! # Lexing preprocessing tokens (6.4)

Header names meet the rest by longest match. The rest are read by one automaton (`Token.automaton`),
which reads the words of them all (`Token.lang_iff`), so that no character is read once per kind; a
character that starts none of them is a token of the last kind. -/

namespace FiniteStream.Lexer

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

/-! ## The kinds, for the lexer (6.4p1) -/

/-- **DD 6.4p1, 6.4p3** `Behavior.otherCategory`: where no longer token starts, a non-white-space
character is a token of one character, of the last kind if of no other. -/
@[expose]
public
def NonWhiteSpace (c : Char) : Prop := ¬WhiteSpace c

public
instance : DecidablePred NonWhiteSpace := fun _ => inferInstanceAs (Decidable (¬_))
public
instance : CharClass NonWhiteSpace := .any _

namespace PreprocessingToken

public
theorem of_word {header w} : Token.Word w → PreprocessingToken header w
  | .inl h                        => .identifier         w h
  | .inr $ .inl h                 => .pp_number          w h
  | .inr $ .inr $ .inl h          => .character_constant w h
  | .inr $ .inr $ .inr $ .inl h   => .string_literal     w h
  | .inr $ .inr $ .inr $ .inr h   => .punctuator         w h

/-- Every non-white-space character is a preprocessing token on its own. -/
public
theorem single {header c} (hc : ¬WhiteSpace c) : PreprocessingToken header [c] :=
  (Classical.em (Token.Word [c])).elim of_word fun h => .other c
    ⟨hc, HeaderName.not_singleton, h ∘ .inl, h ∘ .inr ∘ .inl, h ∘ .inr ∘ .inr ∘ .inl,
      h ∘ .inr ∘ .inr ∘ .inr ∘ .inl, h ∘ .inr ∘ .inr ∘ .inr ∘ .inr⟩

public
theorem iff_word {header w} :
    PreprocessingToken header w ↔ (header ∧ HeaderName w) ∨ Token.Word w ∨ Single NonWhiteSpace w where
  mp
    | .header_name        _ h hb  => .inl ⟨hb, h⟩
    | .identifier         _ h     => .inr $ .inl $ .inl h
    | .pp_number          _ h     => .inr $ .inl $ .inr $ .inl h
    | .character_constant _ h     => .inr $ .inl $ .inr $ .inr $ .inl h
    | .string_literal     _ h     => .inr $ .inl $ .inr $ .inr $ .inr $ .inl h
    | .punctuator         _ h     => .inr $ .inl $ .inr $ .inr $ .inr $ .inr h
    | .other              c ⟨h, _⟩ => .inr $ .inr ⟨c, h, rfl⟩
  mpr
    | .inl ⟨hb, h⟩           => .header_name w h hb
    | .inr $ .inl h          => of_word h
    | .inr $ .inr ⟨_, h, e⟩  => e ▸ single h

/-- What the automaton reads to a state that accepts is a token. -/
public
theorem of_read {header w q} (h : w.foldlM Token.step .start = some q) (hq : Token.accept q) :
    PreprocessingToken header w :=
  of_word $ Token.lang_iff.mp $ show (w.foldlM Token.step .start).any Token.accept from h ▸ hq

/-- **Where a token ends**: before a character that the automaton's state after it does not take,
if no header name goes on there. -/
public
theorem stop {header : Bool} {w q c x} (h : w.foldlM Token.step .start = some q) (hq : Token.accept q)
    (hc : Token.step q c = none) (hh : header → ¬HeaderName (w ++ c :: x)) : ¬PreprocessingToken header (w ++ c :: x) :=
  fun ht => match iff_word.mp ht with
  | .inl ⟨hb, hn⟩ => hh hb hn
  | .inr $ .inl hw =>
    have : (w ++ c :: x).foldlM Token.step .start = none := List.foldlM_append.trans $ h ▸ congrArg (· >>= _) hc
    nomatch (congrArg (Option.any Token.accept) this).symm.trans (Token.lang_iff.mpr hw)
  | .inr $ .inr ⟨_, _, e⟩ => match w, h with
    | [], rfl => nomatch hq
    | _ :: _, _ => nomatch (List.append_eq_nil_iff.mp (List.cons.inj e).right).right

/-- No token starts with white space. -/
public
theorem not_whiteSpace {header a w} (h : PreprocessingToken header (a :: w)) (ha : WhiteSpace a) : False :=
  match iff_word.mp h with
  | .inl ⟨_, h⟩ => HeaderName.not_start (nomatch · ▸ ha) (nomatch · ▸ ha) h
  | .inr $ .inl h => match a, ha, Token.lang_iff.mpr h with
    | _, .space, h | _, .horizontalTab, h | _, .newLine, h | _, .verticalTab, h | _, .formFeed, h => nomatch h
  | .inr $ .inr ⟨_, h, e⟩ => h ((List.cons.inj e).left ▸ ha)

end PreprocessingToken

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

/-- The tokens other than header names: `nonOther`, or else one character. -/
@[expose, inline]
public
def withoutHeader : Lexer (PreprocessingToken false) :=
  (orFallback nonOther NonWhiteSpace).subst fun _ => (PreprocessingToken.iff_word.trans (by simp)).symm

/-- Header names and the other tokens, by longest match.

**DD 6.4p4** `Behavior.longestOverHeader`: `"a\"b"` is a string literal, though `"a\"` is a
header name. -/
@[expose, inline]
public
def withHeader : Lexer (PreprocessingToken true) :=
  (longest headerName withoutHeader).subst fun _ =>
    (or_congr_right PreprocessingToken.iff_word).trans $ (by simp : _ ↔ _).trans PreprocessingToken.iff_word.symm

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
    withoutHeader.runN origin 0 = (step 0 c t <|> if NonWhiteSpace c then some (t, 1) else none) :=
  congrArg fun o : Option (Char × ρ) =>
    (o >>= (step 0).uncurry) <|>
    (o >>= fun (c, t) => if NonWhiteSpace c then some (t, 1) else none)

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
