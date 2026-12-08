import C17.Spec.PreprocessingToken
import C17.Impl.CharactersLexer
import C17.Impl.Lexer

/-! # Lexing preprocessing tokens (6.4)

Each kind of preprocessing token gets a lexer, built from combinators, with a proof that it lexes
the language of the grammar. Where the grammar's choices overlap (an identifier `L` against a
character constant `L'x'`, the punctuator `.` against the pp-number `.5`), `longest` takes the
longer match; elsewhere the first character decides. -/

open FiniteStream Lexer

/-! ## Character classes -/

/-- The letters of `pp-number e sign` and its kin (6.4.8). -/
def ExponentChar (c : Char) : Prop := c = 'e' ∨ c = 'E' ∨ c = 'p' ∨ c = 'P'
/-- A nondigit that cannot start `e sign` and its kin. -/
def NonexponentNondigit (c : Char) : Prop := Nondigit c ∧ ¬ExponentChar c
def SimpleEscapeChar (c : Char) : Prop := c ∈ ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v']
/-- The character of a `c-char` that is not an escape sequence. -/
def CPlain (c : Char) : Prop := c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n'
/-- The character of an `s-char` that is not an escape sequence. -/
def SPlain (c : Char) : Prop := c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n'
def CharPrefix (c : Char) : Prop := c = 'L' ∨ c = 'u' ∨ c = 'U'
def UOrL (c : Char) : Prop := c = 'U' ∨ c = 'L'
/-- The punctuators of one character. -/
def singlePunctuators : List Char :=
  ['[', ']', '(', ')', '{', '}', '.', '&', '*', '+', '-', '~', '!', '/', '%', '<', '>', '^', '|', '?',
   ':', ';', '=', ',', '#']
/-- A non-white-space character that is no one-character token of another kind: by `other_iff`, the
characters of the last kind of preprocessing token.

**DD 6.4p1, 6.4p3** `Behavior.otherCategory`. -/
def OtherChar (c : Char) : Prop :=
  ¬WhiteSpace c ∧ ¬Nondigit c ∧ ¬Digit c ∧ c ∉ singlePunctuators

instance : DecidablePred Sign := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred ExponentChar := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred NonexponentNondigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred SimpleEscapeChar := fun _ => inferInstanceAs (Decidable (_ ∈ _))
instance : DecidablePred CPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred SPlain := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred CharPrefix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred UOrL := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred HChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred QChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))
/-- Membership in `singlePunctuators` by comparisons, not by a search of the list. -/
def isSinglePunctuator : Char → Bool
  | '[' | ']' | '(' | ')' | '{' | '}' | '.' | '&' | '*' | '+' | '-' | '~' | '!' | '/' | '%' | '<'
  | '>' | '^' | '|' | '?' | ':' | ';' | '=' | ',' | '#' => true
  | _ => false

theorem isSinglePunctuator_iff (c : Char) : isSinglePunctuator c = true ↔ c ∈ singlePunctuators := by
  unfold isSinglePunctuator
  split <;> simp_all [singlePunctuators]

instance (c : Char) : Decidable (c ∈ singlePunctuators) :=
  decidable_of_iff _ (isSinglePunctuator_iff c)
instance : DecidablePred OtherChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))

section
open CharSet (maxChar)

instance : CharClass Nondigit where
  ranges := [('_', '_'), ('a', 'z'), ('A', 'Z')]
  mem c h := by unfold Nondigit at h; char_ranges c
instance : CharClass Sign where
  ranges := [('+', '+'), ('-', '-')]
  mem c h := by unfold Sign at h; char_ranges c
instance : CharClass ExponentChar where
  ranges := [('e', 'e'), ('E', 'E'), ('p', 'p'), ('P', 'P')]
  mem c h := by unfold ExponentChar at h; char_ranges c
instance : CharClass NonexponentNondigit where
  ranges := [('_', '_'), ('a', 'd'), ('f', 'o'), ('q', 'z'), ('A', 'D'), ('F', 'O'), ('Q', 'Z')]
  mem c h := by unfold NonexponentNondigit Nondigit ExponentChar at h; char_ranges c
instance : CharClass SimpleEscapeChar where
  ranges := [('\'', '\''), ('"', '"'), ('?', '?'), ('\\', '\\'), ('a', 'b'), ('f', 'f'), ('n', 'n'),
    ('r', 'r'), ('t', 't'), ('v', 'v')]
  mem c h := by simp only [SimpleEscapeChar, List.mem_cons, List.not_mem_nil, or_false] at h; char_ranges c
instance : CharClass CPlain where
  ranges := [('\x00', '\t'), ('\x0B', '&'), ('(', '['), (']', maxChar)]
  mem c h := by unfold CPlain at h; char_ranges c
instance : CharClass SPlain where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', '['), (']', maxChar)]
  mem c h := by unfold SPlain at h; char_ranges c
instance : CharClass CharPrefix where
  ranges := [('L', 'L'), ('u', 'u'), ('U', 'U')]
  mem c h := by unfold CharPrefix at h; char_ranges c
instance : CharClass UOrL where
  ranges := [('U', 'U'), ('L', 'L')]
  mem c h := by unfold UOrL at h; char_ranges c
instance : CharClass HChar where
  ranges := [('\x00', '\t'), ('\x0B', '='), ('?', maxChar)]
  mem c h := by unfold HChar at h; char_ranges c
instance : CharClass QChar where
  ranges := [('\x00', '\t'), ('\x0B', '!'), ('#', maxChar)]
  mem c h := by unfold QChar at h; char_ranges c
instance : CharClass OtherChar where
  ranges := [('\x00', '\x08'), ('\x0D', '\x1F'), ('"', '"'), ('$', '$'), ('\'', '\''), ('@', '@'),
    ('\\', '\\'), ('`', '`'), ('\x7F', maxChar)]
  mem c h := by
    simp only [OtherChar, WhiteSpace, Nondigit, Digit, singlePunctuators, List.mem_cons,
      List.not_mem_nil, or_false] at h
    char_ranges c
end

/-- Digits need no escape. -/
theorem ne_of_hex {c} (h : HexadecimalDigit c) : c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n' := by
  simp only [HexadecimalDigit, Digit, Char.le_iff_toNat_le, ne_eq, ← Char.toNat_inj,
    Char.reduceToNat] at *
  omega

theorem cPlain_of_hex {c} (h : HexadecimalDigit c) : CPlain c :=
  match ne_of_hex h with | ⟨h₁, _, h₃, h₄⟩ => ⟨h₁, h₃, h₄⟩

theorem sPlain_of_hex {c} (h : HexadecimalDigit c) : SPlain c :=
  match ne_of_hex h with | ⟨_, h₂, h₃, h₄⟩ => ⟨h₂, h₃, h₄⟩

theorem hex_of_octal {c} (h : OctalDigit c) : HexadecimalDigit c :=
  .inl ⟨h.1, Char.le_trans h.2 (by decide)⟩

theorem nondigit_of_exponent : ∀ {c}, ExponentChar c → Nondigit c
  | _, .inl rfl | _, .inr (.inl rfl) | _, .inr (.inr (.inl rfl)) | _, .inr (.inr (.inr rfl)) =>
    .inr (by decide)

namespace PreprocessingToken

/-! ## Universal character names (6.4.3) -/

abbrev hex := sat HexadecimalDigit

@[inline] def hexQuad : Lexer HexQuad := (hex.seq (hex.seq (hex.seq hex))).subst fun w => {
  mp h := match w, h with
    | _, ⟨_, _, ⟨a, ha, rfl⟩, ⟨_, _, ⟨b, hb, rfl⟩, ⟨_, _, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
      .mk a b c d ha hb hc hd
  mpr h := match w, h with
    | _, .mk a b c d ha hb hc hd =>
      ⟨_, _, ⟨a, ha, rfl⟩, ⟨_, _, ⟨b, hb, rfl⟩, ⟨_, _, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩
}

/-- A universal character name after its backslash. -/
@[inline] def ucnTail : Lexer fun w => UniversalCharacterName ('\\' :: w) :=
  (((eq 'u').seq hexQuad).orElse ((eq 'U').seq (hexQuad.seq hexQuad))).subst fun w => {
    mp h := match w, h with
      | _, .inl ⟨_, q, ⟨_, rfl, rfl⟩, hq, rfl⟩ => .u q hq
      | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨q₁, q₂, h₁, h₂, rfl⟩, rfl⟩ => .U q₁ q₂ h₁ h₂
    mpr h := match w, h with
      | _, .u q hq => .inl ⟨_, q, ⟨_, rfl, rfl⟩, hq, rfl⟩
      | _, .U q₁ q₂ h₁ h₂ => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨q₁, q₂, h₁, h₂, rfl⟩, rfl⟩
  }

@[inline] def ucn : Lexer UniversalCharacterName := ((eq '\\').seq ucnTail).subst fun w => {
  mp h := match w, h with | _, ⟨_, _, ⟨_, rfl, rfl⟩, h, rfl⟩ => h
  mpr h := match w, h with
    | _, .u q hq => ⟨_, _, ⟨_, rfl, rfl⟩, .u q hq, rfl⟩
    | _, .U q₁ q₂ h₁ h₂ => ⟨_, _, ⟨_, rfl, rfl⟩, .U q₁ q₂ h₁ h₂, rfl⟩
}

/-! ## Identifiers (6.4.2.1) -/

@[inline] def identifierNondigit : Lexer IdentifierNondigit := (sat Nondigit).orElse ucn

abbrev IdentifierChar (w : List Char) : Prop := IdentifierNondigit w ∨ Single Digit w

theorem identifier_iff {w} : Identifier w ↔
    ∃ u v, IdentifierNondigit u ∧ Star IdentifierChar v ∧ w = u ++ v where
  mp h := h.rec (fun n hn => ⟨n, [], hn, .nil, (List.append_nil n).symm⟩)
    (fun _ n _ hn ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ n, hu, hv.snoc (.inl hn), e ▸ List.append_assoc ..⟩)
    (fun _ d _ hd ⟨u, v, hu, hv, e⟩ =>
      ⟨u, v ++ [d], hu, hv.snoc (.inr ⟨d, hd, rfl⟩), e ▸ List.append_assoc ..⟩)
  mpr h := match w, h with
    | _, ⟨u, _, hu, hv, rfl⟩ => Star.foldl (fun s t hs ht => match t, ht with
        | _, .inl hn => .tail_nondigit s _ hs hn
        | _, .inr ⟨d, hd, rfl⟩ => .tail_digit s d hs hd) (.nondigit u hu) hv

@[inline] def ident : Lexer Identifier :=
  (identifierNondigit.seq (many (identifierNondigit.orElse (sat Digit)))).subst fun _ =>
    identifier_iff.symm

/-! ## Preprocessing numbers (6.4.8) -/

/-- How a pp-number starts: `digit` or `. digit`. -/
abbrev ppHead := (sat Digit).orElse ((eq '.').seq (sat Digit))

/-- What a pp-number continues with, one choice per first character: `e` and its kin start
`e sign` or else are an `identifier-nondigit`. -/
abbrev ppTail :=
  (((sat Digit).orElse (eq '.')).orElse ucn).orElse
    ((sat NonexponentNondigit).orElse ((sat ExponentChar).seq (sat Sign).opt))

theorem ppNumber_iff {w} : PPNumber w ↔ ∃ u v, ppHead.Lang u ∧ Star ppTail.Lang v ∧ w = u ++ v where
  mp h := h.rec (fun d hd => ⟨[d], [], .inl ⟨d, hd, rfl⟩, .nil, rfl⟩)
    (fun d hd => ⟨['.', d], [], .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, .nil, rfl⟩)
    (fun _ d _ hd ⟨u, v, hu, hv, e⟩ =>
      ⟨u, v ++ [d], hu, hv.snoc (.inl (.inl (.inl ⟨d, hd, rfl⟩))), e ▸ List.append_assoc ..⟩)
    (fun _ n _ hn ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ n, hu, hv.snoc (match hn with
        | .inr h => .inl (.inr h)
        | .inl ⟨c, hc, e⟩ => .inr <| if he : ExponentChar c then
            .inr ⟨_, [], ⟨c, he, e⟩, .inr rfl, (List.append_nil _).symm⟩
          else .inl ⟨c, ⟨hc, he⟩, e⟩), e ▸ List.append_assoc ..⟩)
    (fun _ c₁ c₂ _ he hc ⟨u, v, hu, hv, e⟩ =>
      ⟨u, v ++ [c₁, c₂], hu, hv.snoc (.inr (.inr ⟨_, _, ⟨c₁, he, rfl⟩, .inl ⟨c₂, hc, rfl⟩, rfl⟩)),
        e ▸ List.append_assoc ..⟩)
    (fun _ _ ⟨u, v, hu, hv, e⟩ =>
      ⟨u, v ++ ['.'], hu, hv.snoc (.inl (.inl (.inr ⟨_, rfl, rfl⟩))), e ▸ List.append_assoc ..⟩)
  mpr h := match w, h with
    | _, ⟨u, _, hu, hv, rfl⟩ => Star.foldl (fun s t hs ht => match t, ht with
        | _, .inl (.inl (.inl ⟨d, hd, rfl⟩)) => .tail_digit s d hs hd
        | _, .inl (.inl (.inr ⟨_, rfl, rfl⟩)) => .tail_dot s hs
        | _, .inl (.inr h) => .tail_nondigit s _ hs (.inr h)
        | _, .inr (.inl ⟨c, hc, rfl⟩) => .tail_nondigit s _ hs (.inl ⟨c, hc.1, rfl⟩)
        | _, .inr (.inr ⟨_, _, ⟨c, he, rfl⟩, .inl ⟨d, hd, rfl⟩, rfl⟩) => .tail_sign s c d hs he hd
        | _, .inr (.inr ⟨_, _, ⟨c, he, rfl⟩, .inr rfl, rfl⟩) =>
          .tail_nondigit s _ hs (.inl ⟨c, nondigit_of_exponent he, rfl⟩))
      (match u, hu with
        | _, .inl ⟨d, hd, rfl⟩ => .digit d hd
        | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩ => .dot_digit d hd) hv

@[inline] def ppNumber : Lexer PPNumber := (ppHead.seq (many ppTail)).subst fun _ => ppNumber_iff.symm

/-! ## Escape sequences (6.4.4.4) -/

/-- An escape sequence, with octal and hexadecimal escape sequences cut after their first digit.
The rest of their digits read as `c-char`s or `s-char`s of their own, which leaves each
`c-char-sequence` and `s-char-sequence` the same set of words (`star_escape`), but lets one
character decide each step. Which digits make up an escape sequence (6.4.4.4p7) is a question for
its value, not for where a token ends.

**DD 6.4.4.4p7** `Behavior.escapeDigits`. -/
abbrev escape := (eq '\\').seq
  ((((sat SimpleEscapeChar).orElse (sat OctalDigit)).orElse ((eq 'x').seq hex)).orElse ucnTail)

theorem escape_sub : ∀ {w}, escape.Lang w → EscapeSequence w
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inl ⟨c, hc, rfl⟩)), rfl⟩ => .inl ⟨c, hc, rfl⟩
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inr ⟨a, ha, rfl⟩)), rfl⟩ => .inr (.inl (.one a ha))
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩), rfl⟩ =>
    .inr (.inr (.inl (.head d hd)))
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inr h, rfl⟩ => .inr (.inr (.inr h))

theorem _root_.HexadecimalEscapeSequence.ne_nil : ∀ {w}, HexadecimalEscapeSequence w → w ≠ []
  | _, .head .. => List.cons_ne_nil _ _
  | _, .tail s .. => List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _)

theorem escapeSequence_ne_nil : ¬EscapeSequence []
  | .inr (.inr (.inl h)) => h.ne_nil rfl

section
variable {P : Char → Prop} (hP : ∀ c, HexadecimalDigit c → P c)
include hP

theorem star_hexadecimal : ∀ {w}, HexadecimalEscapeSequence w →
    Star (fun w => Single P w ∨ escape.Lang w) w
  | _, .head d hd =>
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩), rfl⟩)
  | _, .tail _ d h hd => (star_hexadecimal h).snoc (.inl ⟨d, hP d hd, rfl⟩)

theorem star_escapeSequence : ∀ {w}, EscapeSequence w → Star (fun w => Single P w ∨ escape.Lang w) w
  | _, .inl ⟨c, hc, rfl⟩ => .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inl ⟨c, hc, rfl⟩)), rfl⟩)
  | _, .inr (.inl (.one a ha)) => one a ha
  | _, .inr (.inl (.two a b ha hb)) => (one a ha).snoc (.inl (digit hb))
  | _, .inr (.inl (.three a b c ha hb hc)) => ((one a ha).snoc (.inl (digit hb))).snoc (.inl (digit hc))
  | _, .inr (.inr (.inl h)) => star_hexadecimal hP h
  | _, .inr (.inr (.inr (.u q hq))) => .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inr (.u q hq), rfl⟩)
  | _, .inr (.inr (.inr (.U q₁ q₂ h₁ h₂))) =>
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inr (.U q₁ q₂ h₁ h₂), rfl⟩)
where
  one a (ha : OctalDigit a) : Star (fun w => Single P w ∨ escape.Lang w) ['\\', a] :=
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inr ⟨a, ha, rfl⟩)), rfl⟩)
  digit {b} (hb : OctalDigit b) : Single P [b] := ⟨b, hP b (hex_of_octal hb), rfl⟩

/-- Escape sequences cut after one digit read the same sequences of characters. -/
theorem star_escape {w} : Star (fun w => Single P w ∨ EscapeSequence w) w ↔
    Star (fun w => Single P w ∨ escape.Lang w) w where
  mp := Star.flatten fun
    | _, .inl h => .single (.inl h)
    | _, .inr h => star_escapeSequence hP h
  mpr := Star.mono fun _ h => h.imp id escape_sub

end

/-- `c-char-sequence` and `s-char-sequence`, for the characters `P` that need no escape. -/
@[inline] def escapedSequence (P : Char → Prop) [DecidablePred P] [CharClass P]
    (hP : ∀ c, HexadecimalDigit c → P c) (hd : (sat P).first.Disjoint escape.first := by decide) :
    Lexer (Sequence fun w => Single P w ∨ EscapeSequence w) :=
  let x := (sat P).orElse escape rfl hd
  (x.seq (many x rfl rfl) rfl).subst fun _ =>
    (((Sequence.iff_star' fun | .inr h => escapeSequence_ne_nil h).trans
      (and_congr_left' (star_escape hP))).trans (Star.cons_iff (x.not_nil rfl))).symm

/-! ## Character constants (6.4.4.4) and string literals (6.4.5) -/

@[inline] def cChars : Lexer (Sequence CChar) := escapedSequence CPlain fun _ => cPlain_of_hex
@[inline] def sChars : Lexer (Sequence SChar) := escapedSequence SPlain fun _ => sPlain_of_hex

@[inline] def charConst : Lexer CharacterConstant :=
  ((sat CharPrefix).opt.seq ((eq '\'').seq (cChars.seq (eq '\'')))).subst fun w => {
    mp h := match w, h with
      | _, ⟨_, _, .inl ⟨p, hp, rfl⟩, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
        .mk (some ⟨p, hp⟩) s hs
      | _, ⟨_, _, .inr rfl, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
        .mk none s hs
    mpr h := match w, h with
      | _, .mk p s hs => ⟨p, _, match p with | some ⟨c, hc⟩ => .inl ⟨c, hc, rfl⟩ | none => .inr rfl,
        ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  }

@[inline] def encodingPrefix : Lexer EncodingPrefix :=
  (((eq 'u').seq (eq '8').opt).orElse (sat UOrL)).subst fun w => {
    mp h := match w, h with
      | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩ => .inl rfl
      | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩ => .inr (.inl rfl)
      | _, .inr ⟨_, .inl rfl, rfl⟩ => .inr (.inr (.inl rfl))
      | _, .inr ⟨_, .inr rfl, rfl⟩ => .inr (.inr (.inr rfl))
    mpr h := match w, h with
      | _, .inl rfl => .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩
      | _, .inr (.inl rfl) => .inl ⟨_, [], ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩
      | _, .inr (.inr (.inl rfl)) => .inr ⟨_, .inl rfl, rfl⟩
      | _, .inr (.inr (.inr rfl)) => .inr ⟨_, .inr rfl, rfl⟩
  }

@[inline] def stringLit : Lexer StringLiteral :=
  (encodingPrefix.opt.seq ((eq '"').seq (sChars.opt.seq (eq '"')))).subst fun w => {
    mp h := match w, h with
      | _, ⟨p, _, hp, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
        match p, hp, s, hs with
        | p, .inl hp, s, .inl hs => .mk (some ⟨p, hp⟩) (some ⟨s, hs⟩)
        | p, .inl hp, _, .inr rfl => .mk (some ⟨p, hp⟩) none
        | _, .inr rfl, s, .inl hs => .mk none (some ⟨s, hs⟩)
        | _, .inr rfl, _, .inr rfl => .mk none none
    mpr h := match w, h with
      | _, .mk p s => ⟨p, _, match p with | some ⟨_, h⟩ => .inl h | none => .inr rfl,
        ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, match s with | some ⟨_, h⟩ => .inl h | none => .inr rfl,
          ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  }

/-! ## Punctuators (6.4.6) and header names (6.4.7) -/

/-- The trie of the punctuators, built once. -/
def punctuatorTrie : Trie := .ofList (punctuators.map String.toList)

@[inline] def punct : Lexer Punctuator := oneOf (punctuators.map String.toList) punctuatorTrie

theorem sequence_single_iff {p : Char → Prop} {w} :
    Sequence (Single p) w ↔ ∃ u v, Single p u ∧ (∀ c ∈ v, p c) ∧ w = u ++ v :=
  Sequence.iff_star.trans <| exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_left' Star.single_iff)

@[inline] def headerName : Lexer HeaderName :=
  (((eq '<').seq ((plus HChar).seq (eq '>'))).orElse
    ((eq '"').seq ((plus QChar).seq (eq '"')))).subst fun w => {
    mp h := match w, h with
      | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ =>
        .angle s (sequence_single_iff.mpr hs)
      | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ =>
        .quote s (sequence_single_iff.mpr hs)
    mpr h := match w, h with
      | _, .angle s hs =>
        .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, sequence_single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
      | _, .quote s hs =>
        .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, sequence_single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  }

/-! ## Each non-white-space character that cannot be one of the above (6.4) -/

theorem mem_filterMap_singleton {c : Char} {ws : List (List Char)} :
    [c] ∈ ws ↔ c ∈ ws.filterMap fun | [d] => some d | _ => none where
  mp h := List.mem_filterMap.mpr ⟨[c], h, rfl⟩
  mpr h := match List.mem_filterMap.mp h with
    | ⟨[_], hw, e⟩ => Option.some.inj e ▸ hw

theorem punctuator_single {c} : Punctuator [c] ↔ c ∈ singlePunctuators :=
  mem_filterMap_singleton.trans (iff_of_eq (congrArg (c ∈ ·) (by decide)))

theorem identifier_single {c} : Identifier [c] ↔ Nondigit c where
  mp h := match identifier_iff.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => (List.cons.inj e).1 ▸ hd
    | ⟨_, _, .inr (.u ..), _, e⟩ => nomatch (List.cons.inj e).2
    | ⟨_, _, .inr (.U ..), _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .nondigit [c] (.inl ⟨c, h, rfl⟩)

theorem ppNumber_single {c} : PPNumber [c] ↔ Digit c where
  mp h := match ppNumber_iff.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => (List.cons.inj e).1 ▸ hd
    | ⟨_, _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, rfl⟩, rfl⟩, _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .digit c h

theorem headerName_single {c} : ¬HeaderName [c] := (go · rfl)
where
  go {w} : HeaderName w → w ≠ [c]
    | .angle s _, e | .quote s _, e =>
      List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _) (List.cons.inj e).2

theorem two_le_length {p q : List Char} {a b c : Char} : p ++ a :: (q ++ [b]) ≠ [c] := fun e => by
  have := congrArg List.length e; simp at this; omega

theorem characterConstant_single {c} : ¬CharacterConstant [c] := (go · rfl)
where
  go {w} : CharacterConstant w → w ≠ [c] | .mk .. => two_le_length

theorem stringLiteral_single {c} : ¬StringLiteral [c] := (go · rfl)
where
  go {w} : StringLiteral w → w ≠ [c] | .mk .. => two_le_length

theorem other_iff {c} : OtherChar c ↔ ¬WhiteSpace c ∧ ¬HeaderName [c] ∧ ¬Identifier [c] ∧
    ¬PPNumber [c] ∧ ¬CharacterConstant [c] ∧ ¬StringLiteral [c] ∧ ¬Punctuator [c] where
  mp
    | ⟨hw, hn, hd, hp⟩ => ⟨hw, headerName_single, hn ∘ identifier_single.mp, hd ∘ ppNumber_single.mp,
      characterConstant_single, stringLiteral_single, hp ∘ punctuator_single.mp⟩
  mpr
    | ⟨hw, _, hi, hn, _, _, hp⟩ =>
      ⟨hw, hi ∘ identifier_single.mpr, hn ∘ ppNumber_single.mpr, hp ∘ punctuator_single.mpr⟩

/-! ## Preprocessing tokens (6.4) -/

/-- Every kind but the last. Identifiers, character constants and string literals can start alike,
as can pp-numbers and punctuators; no two kinds from different groups can. -/
abbrev nonOther := (longest ident (longest charConst stringLit)).orElse (longest ppNumber punct)

theorem lang_false {w} : (longest nonOther (sat OtherChar)).Lang w ↔ PreprocessingToken false w where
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

@[inline] def lexNoHeader : Lexer (PreprocessingToken false) :=
  (longest nonOther (sat OtherChar)).subst fun _ => lang_false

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
constitute a preprocessing token" (6.4p4), by `Lexeme.take_offset` and `Lexeme.le_offset`. -/
@[inline] def lexeme? (header : Bool) (origin : ρ) :
    Option (Lexeme (PreprocessingToken header) origin) :=
  -- Each branch names its lexer, so that its `run` specializes to `ρ`.
  match header with
  | false => lexNoHeader.lexeme? origin
  | true => lexHeader.lexeme? origin

theorem lexeme?_eq (header : Bool) (origin : ρ) : lexeme? header origin = (lex header).lexeme? origin := by
  cases header <;> rfl

/-- Whether all of `s` is a preprocessing token. Instances call this rather than `lex.accepts`
because the compiler does not specialize inside an instance body. -/
@[specialize] def accepts (header : Bool) (s : ρ) : Bool :=
  match header with
  | false => lexNoHeader.accepts s
  | true => lexHeader.accepts s

theorem accepts_eq (header : Bool) (s : ρ) : accepts header s = (lex header).accepts s := by
  cases header <;> rfl

end PreprocessingToken

/-! ## Decision procedures -/

open PreprocessingToken in
instance {ρ} [FiniteStream ρ Char] (header) (s : ρ) : Decidable (PreprocessingToken header (toList s)) :=
  decidable_of_iff (accepts header s) (accepts_eq header s ▸ (lex header).accepts_iff s)

open PreprocessingToken in
instance (header) : DecidablePred (PreprocessingToken header) :=
  fun l => decidable_of_iff (accepts header l) (accepts_eq header l ▸ (lex header).accepts_iff l)
