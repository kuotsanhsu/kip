module

public import C17.Impl.PPTokenBase

@[expose] public section

/-! # Lexing character constants (6.4.4.4) and string literals (6.4.5)

Both are a run of plain characters and escape sequences between quotes. The run is read by
`starOr`, which compares each plain character and calls the escape lexer only at a backslash. -/

open FiniteStream Lexer

namespace PreprocessingToken

/-! ## Escape sequences (6.4.4.4) -/

/-- An escape sequence, with octal and hexadecimal escape sequences cut after their first digit.
The rest of their digits read as *c-char*s or *s-char*s of their own, which leaves each
*c-char-sequence* and *s-char-sequence* the same set of words (`star_escape`), but lets one
character decide each step. Which digits make up an escape sequence (§6.4.4.4p7) is a question
for its value, not for where a token ends.

**DD 6.4.4.4p7** `Behavior.escapeDigits`. -/
abbrev escape := (eq '\\').seq
  ((((sat SimpleEscapeChar).orElse (sat OctalDigit)).orElse ((eq 'x').seq hex)).orElse ucnTail)

/-- Each word of `escape` is an escape sequence. -/
theorem escape_sub : ∀ {w}, escape.Lang w → EscapeSequence w
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inl ⟨c, hc, rfl⟩)), rfl⟩ => .simple _ ⟨c, hc, rfl⟩
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inr ⟨a, ha, rfl⟩)), rfl⟩ => .octal _ (.one a ha)
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩), rfl⟩ =>
    .hex _ (.head d hd)
  | _, ⟨_, _, ⟨_, rfl, rfl⟩, .inr h, rfl⟩ => .ucn _ h

theorem _root_.HexadecimalEscapeSequence.ne_nil : ∀ {w}, HexadecimalEscapeSequence w → w ≠ []
  | _, .head .. => List.cons_ne_nil _ _
  | _, .tail s .. => List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _)

theorem escapeSequence_ne_nil : ¬EscapeSequence []
  | .simple _ ⟨_, _, e⟩ => nomatch e
  | .octal _ h => nomatch h
  | .hex _ h => h.ne_nil rfl
  | .ucn _ h => nomatch h

section
variable {P : Char → Prop} (hP : ∀ c, HexadecimalDigit c → P c)
include hP

theorem star_hexadecimal : ∀ {w}, HexadecimalEscapeSequence w →
    Star (fun w => Single P w ∨ escape.Lang w) w
  | _, .head d hd =>
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩), rfl⟩)
  | _, .tail _ d h hd => (star_hexadecimal h).snoc (.inl ⟨d, hP d hd, rfl⟩)

theorem star_escapeSequence : ∀ {w}, EscapeSequence w → Star (fun w => Single P w ∨ escape.Lang w) w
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
    .single (.inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl (.inl (.inr ⟨a, ha, rfl⟩)), rfl⟩)
  digit {b} (hb : OctalDigit b) : Single P [b] := ⟨b, hP b (hex_of_octal hb), rfl⟩

/-- Escape sequences cut after one digit read the same sequences of characters. -/
theorem star_escape {w} : Star (fun w => Single P w ∨ EscapeSequence w) w ↔
    Star (fun w => Single P w ∨ escape.Lang w) w where
  mp := Star.flatten fun | _, .inl h => .single (.inl h) | _, .inr h => star_escapeSequence hP h
  mpr := Star.mono fun _ h => h.imp id escape_sub

end

/-- *c-char-sequence* and *s-char-sequence*, for the characters `P` that need no escape. -/
@[inline] def escapedSequence (P : Char → Prop) [DecidablePred P] [CharClass P]
    (hP : ∀ c, HexadecimalDigit c → P c) (hd : (sat P).first.Disjoint escape.first := by decide) :
    Lexer (Plus fun w => Single P w ∨ EscapeSequence w) :=
  let x := (sat P).orElse escape rfl hd
  (x.seq (starOr P (· == '\\') escape rfl (fun _ hc => mem_singletons_pred (· == '\\') hc) hd rfl)
    rfl).subst fun _ =>
    (((Plus.iff_star' fun | .inr h => escapeSequence_ne_nil h).trans
      (and_congr_left' (star_escape hP))).trans (Star.cons_iff (x.not_nil rfl))).symm

/-! ## Character constants (6.4.4.4) and string literals (6.4.5) -/

/-- §6.4.4.4p1  *c-char-sequence*. -/
@[inline] def cChars : Lexer (Plus CChar) := escapedSequence CPlain fun _ => cPlain_of_hex
/-- §6.4.5p1  *s-char-sequence*. -/
@[inline] def sChars : Lexer (Plus SChar) := escapedSequence SPlain fun _ => sPlain_of_hex

/-- Character constants. -/
@[inline] def charConst : Lexer CharacterConstant :=
  ((sat CharPrefix).opt.seq ((eq '\'').seq (cChars.seq (eq '\'')))).subst fun w =>
    { mp h := match w, h with
        | _, ⟨_, _, .inl ⟨p, hp, rfl⟩,
            ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
          .mk (some ⟨p, hp⟩) s hs
        | _, ⟨_, _, .inr rfl, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
          .mk none s hs
      mpr h := match w, h with
        | _, .mk p s hs =>
          ⟨p, _, match p with | some ⟨c, hc⟩ => .inl ⟨c, hc, rfl⟩ | none => .inr rfl,
            ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ }

/-- §6.4.5p1  *encoding-prefix*: `u8`, `u`, `U` or `L`. -/
@[inline] def encodingPrefix : Lexer EncodingPrefix :=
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
@[inline] def stringLit : Lexer StringLiteral :=
  (encodingPrefix.opt.seq ((eq '"').seq (sChars.opt.seq (eq '"')))).subst fun w =>
    { mp h := match w, h with
        | _, ⟨p, _, hp, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ =>
          match p, hp, s, hs with
          | p, .inl hp, s, .inl hs => .mk (some ⟨p, hp⟩) (some ⟨s, hs⟩)
          | p, .inl hp, _, .inr rfl => .mk (some ⟨p, hp⟩) none
          | _, .inr rfl, s, .inl hs => .mk none (some ⟨s, hs⟩)
          | _, .inr rfl, _, .inr rfl => .mk none none
      mpr h := match w, h with
        | _, .mk p s => ⟨p, _, match p with | some ⟨_, h⟩ => .inl h | none => .inr rfl,
          ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, match s with | some ⟨_, h⟩ => .inl h | none => .inr rfl,
            ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ }

end PreprocessingToken
