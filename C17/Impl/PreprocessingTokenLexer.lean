module

public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer
public import C17.Impl.TokenAutomaton
import C17.Impl.TokenAutomaton.Lang

/-! # Lexing preprocessing tokens (6.4)

Header names meet the rest by longest match. The rest are read by one automaton (`Token.automaton`),
which reads the words of them all (`Token.lang_iff`), so that no character is read once per kind; a
character that starts none of them is a token of the last kind. -/

namespace FiniteStream.Lexer

/-- Header names (6.4.7), in either form. -/
@[inline]
public
def headerName : Lexer HeaderName :=
  let angle := (eq '<').seq ((plus HChar).seq (eq '>'))
  let quote := (eq '"').seq ((plus QChar).seq (eqAgain '"'))
  angle.orElse quote |>.subst fun w => {
    mp h := match w, h with
      | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ => .angle s (Plus.single_iff.mpr hs)
      | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ => .quote s (Plus.single_iff.mpr hs)
    mpr
      | .angle _ hs => .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, Plus.single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
      | .quote _ hs => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, Plus.single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  }

end FiniteStream.Lexer

/-! ## Preprocessing tokens (6.4) -/

namespace FiniteStream.Lexer.preprocessingToken

/-- A `Token.Word` past its first character `c`, with `t` after it. -/
@[specialize]
public
def step {ρ : Type} [FiniteStream ρ Char] (n : Nat) (c : Char) (t : ρ) : Option (ρ × Nat) :=
  Token.step .start c >>= (Token.automaton.runN · t (n + 1))

/-- Every kind but header names and the last, by the automaton. -/
@[inline]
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
@[inline]
public
def withoutHeader : Lexer (PreprocessingToken false) :=
  (orFallback nonOther NonWhiteSpace).subst fun _ => by simp [PreprocessingToken.iff_word]

/-- Header names and the other tokens, by longest match.

**DD 6.4p4** `Behavior.longestOverHeader`: `"a\"b"` is a string literal, though `"a\"` is a
header name. -/
@[inline]
public
def withHeader : Lexer (PreprocessingToken true) :=
  (longest headerName withoutHeader).subst fun _ => by simp [PreprocessingToken.iff_word]

end FiniteStream.Lexer.preprocessingToken

/-- The verified lexer for preprocessing tokens, recognizing header names if `header`. -/
@[inline]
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
@[noinline, specialize]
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
@[specialize]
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
@[specialize]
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
  decidable_of_iff (accepts header s) $ accepts_eq header s ▸ (preprocessingToken header).accepts_iff s

public
instance : DecidablePred (PreprocessingToken header) :=
  fun w => inferInstanceAs $ Decidable $ PreprocessingToken header $ FiniteStream.toList w

end PreprocessingToken
