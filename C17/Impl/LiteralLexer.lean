module

public import C17.Impl.PPTokenBase
import C17.Theory.PreprocessingToken

/-! # Lexing character constants (6.4.4.4) and string literals (6.4.5)

Both are a run of plain characters and escape sequences between quotes. The run is read by
`starOr`, which compares each plain character and calls the escape lexer only at a backslash. -/

namespace FiniteStream.Lexer

/-! ## Escape sequences (6.4.4.4) -/

/-- An escape sequence, with octal and hexadecimal escape sequences cut after their first digit.
The rest of their digits read as *c-char*s or *s-char*s of their own, which leaves each
*c-char-sequence* and *s-char-sequence* the same set of words (`escape.star_iff`), but lets one
character decide each step. Which digits make up an escape sequence (§6.4.4.4p7) is a question
for its value, not for where a token ends.

**DD 6.4.4.4p7** `Behavior.escapeDigits`. -/
public
abbrev escape := (eq '\\').seq ((((sat SimpleEscapeChar).orElse (sat OctalDigit)).orElse
  ((eq 'x').seq hexadecimalDigit)).orElse universalCharacterName.tail)

namespace escape

/-- Each word of `escape` is an escape sequence. -/
public
theorem sub : ∀ {w}, escape.Lang w → EscapeSequence w
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl $ .inl $ .inl ⟨c, hc, rfl⟩, rfl⟩ => .simple _ ⟨c, hc, rfl⟩
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl $ .inl $ .inr ⟨a, ha, rfl⟩, rfl⟩ => .octal _ (.one a ha)
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl $ .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩ =>
    .hex _ (.head d hd)
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inr h, rfl⟩ => .ucn _ h

variable {P : Char → Prop} (hP : ∀ c, HexadecimalDigit c → P c)
include hP

theorem star_hexadecimal : ∀ {w}, HexadecimalEscapeSequence w →
    Star (fun w => Single P w ∨ escape.Lang w) w
  | _, .head d hd =>
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩), rfl⟩)
  | _, .tail _ d h hd => (star_hexadecimal h).snoc (.inl ⟨d, hP d hd, rfl⟩)

theorem star_escapeSequence : ∀ {w}, EscapeSequence w →
    Star (fun w => Single P w ∨ escape.Lang w) w
  | _, .simple _ ⟨c, hc, rfl⟩ =>
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inl ⟨c, hc, rfl⟩)), rfl⟩)
  | _, .octal _ (.one a ha) => one a ha
  | _, .octal _ (.two a b ha hb) => (one a ha).snoc (.inl (digit hb))
  | _, .octal _ (.three a b c ha hb hc) =>
    ((one a ha).snoc (.inl (digit hb))).snoc (.inl (digit hc))
  | _, .hex _ h => star_hexadecimal hP h
  | _, .ucn _ (.u q hq) => .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inr (.u q hq), rfl⟩)
  | _, .ucn _ (.U q₁ q₂ h₁ h₂) => .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inr (.U q₁ q₂ h₁ h₂), rfl⟩)
where
  one a (ha : OctalDigit a) : Star (fun w => Single P w ∨ escape.Lang w) ['\\', a] :=
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl $ .inl $ .inr ⟨a, ha, rfl⟩, rfl⟩)
  digit {b} (hb : OctalDigit b) : Single P [b] := ⟨b, hP b hb.hexadecimal, rfl⟩

/-- Escape sequences cut after one digit read the same sequences of characters. -/
public
theorem star_iff {w} : Star (fun w => Single P w ∨ EscapeSequence w) w ↔
    Star (fun w => Single P w ∨ escape.Lang w) w where
  mp := Star.flatten fun | _, .inl h => .single (.inl h) | _, .inr h => star_escapeSequence hP h
  mpr := Star.mono $ Or.imp id sub

end escape

/-- `escape.runN`, named so that it specializes once per stream type for every literal. -/
@[specialize]
public
def escapeRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  escape.runN s n

/-- *c-char-sequence* and *s-char-sequence*, for the characters `P` that need no escape. -/
@[inline]
def escapedSequence (P : Char → Prop) [DecidablePred P] [CharClass P]
    (hP : ∀ c, HexadecimalDigit c → P c) (hd : (sat P).first.Disjoint escape.first := by decide) :
    Lexer (Plus fun w => Single P w ∨ EscapeSequence w) :=
  let x := (sat P).orElse escape rfl hd
  (x.seq (starOr P escape rfl (· == '\\') (hd := hd) (hff := rfl)
    (gRun := escapeRunN)) rfl).subst fun w => Iff.symm $
    calc Plus (fun w => Single P w ∨ EscapeSequence w) w
     _ ↔ Star (fun w => Single P w ∨ EscapeSequence w) w ∧ w ≠ [] := Plus.iff_star' EscapeSequence.not_nil
     _ ↔ Star (fun w => Single P w ∨ escape.Lang w) w ∧ w ≠ [] := and_congr_left' (escape.star_iff hP)
     _ ↔ ∃ u v, (Single P u ∨ escape.Lang u) ∧ Star (fun w => Single P w ∨ escape.Lang w) v ∧ w = u ++ v :=
      Star.cons_iff (x.not_nil rfl)

/-! ## Character constants (6.4.4.4) and string literals (6.4.5) -/

/-- §6.4.4.4p1  *c-char-sequence*. -/
@[inline]
public
def cCharSequence : Lexer (Plus CChar) := escapedSequence CPlain fun _ h => h.cPlain
/-- §6.4.5p1  *s-char-sequence*. -/
@[inline]
public
def sCharSequence : Lexer (Plus SChar) := escapedSequence SPlain fun _ h => h.sPlain

/-- Character constants. -/
@[expose, inline]
public
def characterConstant : Lexer CharacterConstant :=
  ((sat CharPrefix).opt.seq ((eq '\'').seq (cCharSequence.seq (eq '\'')))).subst fun w =>
    { mp h := match w, h with
        | _, ⟨u, _, hu, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
          match u, Opt.of_single hu with | _, ⟨p, rfl⟩ => .mk p s hs
      mpr h := match w, h with
        | _, .mk p s hs =>
          ⟨p, _, p.single, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩,
            rfl⟩ }

/-- §6.4.5p1  *encoding-prefix*: `u8`, `u`, `U` or `L`. -/
@[expose, inline]
public
def encodingPrefix : Lexer EncodingPrefix :=
  (((eq 'u').seq (eq '8').opt).orElse (sat UOrL)).subst fun w =>
    { mp h := match w, h with
        | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩ => .u8
        | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩ => .u
        | _, .inr ⟨_, .inl rfl, rfl⟩ => .U
        | _, .inr ⟨_, .inr rfl, rfl⟩ => .L
      mpr h := match w, h with
        | _, .u8 => .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩
        | _, .u => .inl ⟨_, [], ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩
        | _, .U => .inr ⟨_, .inl rfl, rfl⟩
        | _, .L => .inr ⟨_, .inr rfl, rfl⟩ }

/-- String literals. -/
@[expose, inline]
public
def stringLiteral : Lexer StringLiteral :=
  (encodingPrefix.opt.seq ((eq '"').seq (sCharSequence.opt.seq (eq '"')))).subst fun w =>
    { mp h := match w, h with
        | _, ⟨u, _, hu, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨v, _, hv, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
          match u, Opt.of_word hu, v, Opt.of_word hv with | _, ⟨p, rfl⟩, _, ⟨s, rfl⟩ => .mk p s
      mpr h := match w, h with
        | _, .mk p s =>
          ⟨p, _, p.word, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, s.word, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩,
            rfl⟩ }

end FiniteStream.Lexer
