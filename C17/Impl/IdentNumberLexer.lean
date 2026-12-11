module

public import C17.Impl.PPTokenBase

@[expose] public section

/-! # Lexing identifiers (6.4.2.1), pp-numbers (6.4.8), punctuators and header names

An identifier or a pp-number is its first part and then a run. The run is read by `starOr`: one
comparison for each plain ASCII character, and a call to a sub-lexer only where a backslash (or,
in a pp-number, `e` and its kin) comes. -/

open FiniteStream Lexer

namespace PreprocessingToken

/-! ## Identifiers (6.4.2.1) -/

/-- §6.4.2.1p1  *identifier-nondigit*: a *nondigit* or a universal character name. -/
@[inline] def identifierNondigit : Lexer IdentifierNondigit := (sat Nondigit).orElse ucn
/-- What continues an identifier: an *identifier-nondigit* or a *digit*. -/
abbrev IdentifierChar (w : List Char) : Prop := IdentifierNondigit w ∨ Single Digit w

/-- The left recursion of *identifier*, read as a first part and a run. -/
theorem identifier_iff {w} : Identifier w ↔
    ∃ u v, IdentifierNondigit u ∧ Star IdentifierChar v ∧ w = u ++ v where
  mp h := h.rec (fun n hn => ⟨n, [], hn, .nil, (List.append_nil n).symm⟩)
    (fun _ n _ hn ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ n, hu, hv.snoc (.inl hn),
      (congrArg (· ++ _) e).trans (List.append_assoc ..)⟩)
    (fun _ d _ hd ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ [d], hu, hv.snoc (.inr ⟨d, hd, rfl⟩),
      (congrArg (· ++ _) e).trans (List.append_assoc ..)⟩)
  mpr h := match w, h with
    | _, ⟨u, _, hu, hv, rfl⟩ => Star.foldl (fun s t hs ht => match t, ht with
        | _, .inl hn => .tail_nondigit s _ hs hn
        | _, .inr ⟨d, hd, rfl⟩ => .tail_digit s d hs hd) (.nondigit u hu) hv

/-- The ASCII characters that continue an identifier: a *nondigit* or a *digit*. -/
abbrev IdentAscii (c : Char) : Prop := Nondigit c ∨ Digit c

instance : CharClass IdentAscii where
  ranges := CharClass.ranges Nondigit ++ CharClass.ranges Digit
  mem := fun _ h => CharSet.mem_append.mpr (h.imp (CharClass.mem _) (CharClass.mem _))

/-- The rest of an identifier, as ASCII characters and universal character names. -/
theorem identTail_star_iff {w} :
    Star (fun u => Single IdentAscii u ∨ UniversalCharacterName u) w ↔ Star IdentifierChar w :=
  congrArg (fun P => Star P w) (funext fun _ => propext
    ⟨fun
      | .inl ⟨c, .inl h, e⟩ => .inl (.inl ⟨c, h, e⟩)
      | .inl ⟨c, .inr h, e⟩ => .inr ⟨c, h, e⟩
      | .inr h => .inl (.inr h),
     fun
      | .inl (.inl ⟨c, h, e⟩) => .inl ⟨c, .inl h, e⟩
      | .inl (.inr h) => .inr h
      | .inr ⟨c, h, e⟩ => .inl ⟨c, .inr h, e⟩⟩) |>.to_iff

/-- Identifiers: an *identifier-nondigit*, then ASCII characters, with a universal character name
read only where a backslash comes. -/
@[inline] def ident : Lexer Identifier :=
  (identifierNondigit.seq
    ((starOr IdentAscii (· == '\\') ucn rfl fun _ hc => mem_singletons_pred (· == '\\') hc).subst
      fun _ => identTail_star_iff)).subst fun _ => identifier_iff.symm

/-! ## Preprocessing numbers (6.4.8) -/

/-- How a pp-number starts: *digit* or `.` *digit*. -/
abbrev ppHead := (sat Digit).orElse ((eq '.').seq (sat Digit))
/-- The characters that continue a pp-number by themselves: a *digit*, `.`, or a *nondigit* that
cannot start `e` *sign*. -/
abbrev PpPlain (c : Char) : Prop := Digit c ∨ c = '.' ∨ NonexponentNondigit c

instance : CharClass PpPlain where
  ranges := CharClass.ranges Digit ++ [('.', '.')] ++ CharClass.ranges NonexponentNondigit
  mem
    | _, .inl h => CharSet.mem_append.mpr (.inl (CharSet.mem_append.mpr (.inl (CharClass.mem _ h))))
    | _, .inr (.inl rfl) => CharSet.mem_append.mpr
        (.inl (CharSet.mem_append.mpr (.inr ⟨_, .head [], Char.le_refl _, Char.le_refl _⟩)))
    | _, .inr (.inr h) => CharSet.mem_append.mpr (.inr (CharClass.mem _ h))

/-- What else continues a pp-number, one choice per first character: a universal character name,
or `e` and its kin, which start `e` *sign* or else are an *identifier-nondigit*. -/
abbrev ppTailExtra := ucn.orElse ((sat ExponentChar).seq (sat Sign).opt)

/-- The left recursion of *pp-number*, read as a first part and a run. -/
theorem ppNumber_iff {w} : PPNumber w ↔ ∃ u v, ppHead.Lang u ∧
    Star (fun t => Single PpPlain t ∨ ppTailExtra.Lang t) v ∧ w = u ++ v where
  mp h := h.rec (fun d hd => ⟨[d], [], .inl ⟨d, hd, rfl⟩, .nil, rfl⟩)
    (fun d hd => ⟨['.', d], [], .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩, .nil, rfl⟩)
    (fun _ d _ hd ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ [d], hu, hv.snoc (.inl ⟨d, .inl hd, rfl⟩),
      (congrArg (· ++ _) e).trans (List.append_assoc ..)⟩)
    (fun _ n _ hn ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ n, hu, hv.snoc (match hn with
        | .inr h => .inr (.inl h)
        | .inl ⟨c, hc, e⟩ => if he : ExponentChar c then
            .inr (.inr ⟨_, [], ⟨c, he, e⟩, .inr rfl, (List.append_nil _).symm⟩)
          else .inl ⟨c, .inr (.inr ⟨hc, he⟩), e⟩),
      (congrArg (· ++ _) e).trans (List.append_assoc ..)⟩)
    (fun _ c₁ c₂ _ he hc ⟨u, v, hu, hv, e⟩ =>
      ⟨u, v ++ [c₁, c₂], hu, hv.snoc (.inr (.inr ⟨_, _, ⟨c₁, he, rfl⟩, .inl ⟨c₂, hc, rfl⟩, rfl⟩)),
        (congrArg (· ++ _) e).trans (List.append_assoc ..)⟩)
    (fun _ _ ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ ['.'], hu, hv.snoc (.inl ⟨'.', .inr (.inl rfl), rfl⟩),
      (congrArg (· ++ _) e).trans (List.append_assoc ..)⟩)
  mpr h := match w, h with
    | _, ⟨u, _, hu, hv, rfl⟩ => Star.foldl (fun s t hs ht => match t, ht with
        | _, .inl ⟨d, .inl hd, rfl⟩ => .tail_digit s d hs hd
        | _, .inl ⟨_, .inr (.inl rfl), rfl⟩ => .tail_dot s hs
        | _, .inl ⟨c, .inr (.inr hc), rfl⟩ => .tail_nondigit s _ hs (.inl ⟨c, hc.1, rfl⟩)
        | _, .inr (.inl h) => .tail_nondigit s _ hs (.inr h)
        | _, .inr (.inr ⟨_, _, ⟨c, he, rfl⟩, .inl ⟨d, hd, rfl⟩, rfl⟩) => .tail_sign s c d hs he hd
        | _, .inr (.inr ⟨_, _, ⟨c, he, rfl⟩, .inr rfl, rfl⟩) =>
          .tail_nondigit s _ hs (.inl ⟨c, nondigit_of_exponent he, rfl⟩))
      (match u, hu with
        | _, .inl ⟨d, hd, rfl⟩ => .digit d hd
        | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨d, hd, rfl⟩, rfl⟩ => .dot_digit d hd) hv

/-- Whether `c` can start `ppTailExtra`. -/
abbrev isPpTailExtra (c : Char) : Bool := c == '\\' || c == 'e' || c == 'E' || c == 'p' || c == 'P'
/-- Preprocessing numbers: `ppHead`, then plain characters, with `ppTailExtra` read only where
`isPpTailExtra` says. -/
@[inline] def ppNumber : Lexer PPNumber :=
  (ppHead.seq (starOr PpPlain isPpTailExtra ppTailExtra rfl fun _ hc =>
    mem_singletons_pred isPpTailExtra hc)).subst fun _ => ppNumber_iff.symm

/-! ## Punctuators (6.4.6) and header names (6.4.7) -/

/-- The trie of the punctuators, built once. -/
@[inline] def punctuatorTrie : Trie := .ofList (punctuators.map String.toList)
/-- Punctuators, by the trie. -/
@[inline] def punct : Lexer Punctuator := oneOf (punctuators.map String.toList) punctuatorTrie

/-- A sequence of one-character words, as its first word and the characters after. -/
theorem sequence_single_iff {p : Char → Prop} {w} :
    Plus (Single p) w ↔ ∃ u v, Single p u ∧ (∀ c ∈ v, p c) ∧ w = u ++ v :=
  Plus.iff_star.trans <| exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_left' Star.single_iff)

/-- Header names, in either form. -/
@[inline] def headerName : Lexer HeaderName :=
  (((eq '<').seq ((plus HChar).seq (eq '>'))).orElse
    ((eq '"').seq ((plus QChar).seq (eq '"')))).subst fun w =>
    { mp h := match w, h with
        | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ =>
          .angle s (sequence_single_iff.mpr hs)
        | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ =>
          .quote s (sequence_single_iff.mpr hs)
      mpr h := match w, h with
        | _, .angle s hs =>
          .inl ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, sequence_single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
        | _, .quote s hs =>
          .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, sequence_single_iff.mp hs, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ }

end PreprocessingToken
