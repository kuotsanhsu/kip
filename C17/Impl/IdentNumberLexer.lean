module

public import C17.Impl.PPTokenBase
public import C17.Theory.PreprocessingToken

/-! # Lexing identifiers (6.4.2.1), pp-numbers (6.4.8), punctuators and header names

An identifier or a pp-number is its first part and then a run. The run is read by `starOr`: one
comparison for each plain ASCII character, and a call to a sub-lexer only where a backslash (or,
in a pp-number, `e` and its kin) comes. -/

namespace FiniteStream.Lexer

/-! ## Identifiers (6.4.2.1) -/

/-- §6.4.2.1p1  *identifier-nondigit*: a *nondigit* or a universal character name. -/
@[expose, inline]
public
def identifierNondigit : Lexer IdentifierNondigit :=
  (sat Nondigit).orElse universalCharacterName

/-- The ASCII characters that continue an identifier: a *nondigit* or a *digit*. -/
public
abbrev identifier.Ascii (c : Char) : Prop := Nondigit c ∨ Digit c

public
instance : CharClass identifier.Ascii := .or Nondigit Digit

/-- The rest of an identifier, read as ASCII characters and universal character names. -/
public
theorem identifier.star_iff {w} :
    Star (fun u => Single Ascii u ∨ UniversalCharacterName u) w ↔
      Star (fun v => IdentifierNondigit v ∨ Single Digit v) w :=
  Star.congr
    ⟨fun
      | .inl ⟨c, .inl h, e⟩ => .inl $ .inl ⟨c, h, e⟩
      | .inl ⟨c, .inr h, e⟩ => .inr ⟨c, h, e⟩
      | .inr h => .inl $ .inr h,
     fun
      | .inl $ .inl ⟨c, h, e⟩ => .inl ⟨c, .inl h, e⟩
      | .inl $ .inr h => .inr h
      | .inr ⟨c, h, e⟩ => .inl ⟨c, .inr h, e⟩⟩

/-- Identifiers: an *identifier-nondigit*, then ASCII characters, with a universal character name
read only where a backslash comes. -/
@[expose, inline]
public
def identifier : Lexer Identifier :=
  (identifierNondigit.seq ((starOr identifier.Ascii universalCharacterName rfl (· == '\\')
    (gRun := universalCharacterNameRunN)).subst
      fun _ => identifier.star_iff)).subst
    fun _ => Identifier.iff_concat.symm

/-! ## Preprocessing numbers (6.4.8) -/

/-- How a pp-number starts: *digit* or `.` *digit*. -/
public
abbrev ppNumber.head := (sat Digit).orElse ((eq '.').seq (sat Digit))
/-- The characters that continue a pp-number by themselves: a *digit*, `.`, or a *nondigit* that
cannot start `e` *sign*. -/
public
abbrev ppNumber.Plain (c : Char) : Prop := Digit c ∨ c = '.' ∨ NonexponentNondigit c

public
instance : CharClass ppNumber.Plain :=
  letI : CharClass fun c => c = '.' ∨ NonexponentNondigit c := .or (· = '.') NonexponentNondigit
  .or Digit _

/-- What else continues a pp-number, one choice per first character: a universal character name,
or `e` and its kin, which start `e` *sign* or else are an *identifier-nondigit*. -/
public
abbrev ppNumber.extra := universalCharacterName.orElse ((sat ExponentChar).seq (sat Sign).opt)

/-- `ppNumber.extra.runN`, named so that it specializes once per stream type. -/
@[expose, specialize]
public
def ppNumber.extraRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  ppNumber.extra.runN s n

/-- The left recursion of *pp-number*, read as a first part and a run. -/
public
theorem ppNumber.iff_concat {w} : PPNumber w ↔
    Concat head.Lang (Star fun t => Single Plain t ∨ extra.Lang t) w where
  mp h := h.rec (fun d hd => .base (.inl ⟨d, hd, rfl⟩))
    (fun d hd => .base (.inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩))
    (fun _ d _ hd ih => ih.snoc (.inl ⟨d, .inl hd, rfl⟩))
    (fun _ _ _ hn ih => ih.snoc (match hn with
        | .inr h => .inr (.inl h)
        | .inl ⟨c, hc, e⟩ => if he : ExponentChar c then
            .inr (.inr ⟨_, [], ⟨c, he, e⟩, .inr rfl, (List.append_nil _).symm⟩)
          else .inl ⟨c, .inr (.inr ⟨hc, he⟩), e⟩))
    (fun _ c₁ c₂ _ he hc ih =>
      ih.snoc (.inr (.inr ⟨_, _, ⟨c₁, he, rfl⟩, .inl ⟨c₂, hc, rfl⟩, rfl⟩)))
    (fun _ _ ih => ih.snoc (.inl ⟨'.', .inr (.inl rfl), rfl⟩))
  mpr h := match w, h with
    | _, ⟨u, _, hu, hv, rfl⟩ => Star.foldl (fun s t hs ht => match t, ht with
        | _, .inl ⟨d, .inl hd, rfl⟩ => .tail_digit s d hs hd
        | _, .inl ⟨_, .inr $ .inl rfl, rfl⟩ => .tail_dot s hs
        | _, .inl ⟨c, .inr $ .inr hc, rfl⟩ => .tail_nondigit s _ hs (.inl ⟨c, hc.1, rfl⟩)
        | _, .inr $ .inl h => .tail_nondigit s _ hs (.inr h)
        | _, .inr $ .inr ⟨_, _, ⟨c, he, rfl⟩, .inl ⟨d, hd, rfl⟩, rfl⟩ => .tail_sign s c d hs he hd
        | _, .inr $ .inr ⟨_, _, ⟨c, he, rfl⟩, .inr rfl, rfl⟩ =>
          .tail_nondigit s _ hs (.inl ⟨c, he.nondigit, rfl⟩))
      (match u, hu with
        | _, .inl ⟨d, hd, rfl⟩ => .digit d hd
        | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩ => .dot_digit d hd) hv

/-- Whether `c` can start `ppNumber.extra`. -/
public
abbrev ppNumber.isExtra (c : Char) : Bool :=
  c == '\\' || c == 'e' || c == 'E' || c == 'p' || c == 'P'
/-- Preprocessing numbers: `ppNumber.head`, then plain characters, with `ppNumber.extra` read only
where `ppNumber.isExtra` says. -/
@[expose, inline]
public
def ppNumber : Lexer PPNumber :=
  (ppNumber.head.seq (starOr ppNumber.Plain ppNumber.extra rfl ppNumber.isExtra
    (gRun := ppNumber.extraRunN))).subst
    fun _ => ppNumber.iff_concat.symm

/-! ## Punctuators (6.4.6) and header names (6.4.7) -/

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

/-- Header names, in either form. -/
@[expose, inline]
public
def headerName : Lexer HeaderName :=
  (((eq '<').seq ((plus HChar).seq (eq '>'))).orElse
    ((eq '"').seq ((plus QChar).seq (eq '"')))).subst fun w =>
    { mp h := match w, h with
        | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ =>
          .angle s (Plus.single_iff.mpr hs)
        | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ =>
          .quote s (Plus.single_iff.mpr hs)
      mpr h := match w, h with
        | _, .angle s hs =>
          .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, Plus.single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
        | _, .quote s hs =>
          .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, Plus.single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ }

end FiniteStream.Lexer
