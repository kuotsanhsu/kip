module

public import C17.Impl.Scanner.Cases
public import C17.Impl.Scanner.Undefined
import C17.Impl.TokenAutomaton.Lang
import C17.Theory.PreprocessingToken

/-! # What phase 3 reads

`step` reads white space, then a comment or a preprocessing token: what it returns at the end and
at white space, comments before the `/` punctuator, a lexeme after white space unless at the end,
and the pieces concatenated give back the input. -/

namespace FiniteStream

variable {ρ : Type} [FiniteStream ρ Char]

/-! ## What `step` reads -/

section
variable {header : Bool} {s : ρ}

public
theorem ppToken?_eq_none (h : Lexer.preprocessingToken.lexeme? header s = none) :
    ppToken? header s = none := by
  simp [ppToken?, h]

public
theorem isSome_ppToken? (h : (Lexer.preprocessingToken.lexeme? header s).isSome) :
    (ppToken? header s).isSome :=
  match e : Lexer.preprocessingToken.lexeme? header s, h with
  | some _, _ => by simp [ppToken?, e]

/-- At the end, nothing. -/
public
theorem element?_nil (h : toList s = []) : element? header s = none :=
  Option.casesEq_none (next?_eq_none.mpr h)

/-- At white space, nothing: no comment and no preprocessing token starts with it. -/
public
theorem element?_whiteSpace {c w} (h : toList s = c :: w) (hc : WhiteSpace c) :
    element? header s = none :=
  (element?_eq_ppToken? h fun e => absurd (e ▸ hc) (by decide)).trans $ ppToken?_eq_none $
    match e : Lexer.preprocessingToken.lexeme? header s with
    | none => rfl
    | some x =>
      have hx : PreprocessingToken header ((c :: w).take x.offset) := h ▸ x.take_offset
      nomatch (match x.offset, hx with
        | 0, h => PreprocessingToken.not_nil h
        | _ + 1, h => PreprocessingToken.not_whiteSpace h hc : False)

/-- **DD 6.4.9p1** `Behavior.commentPrecedence`, **UB 5.1.1.2p1, phase 3**
`Behavior.partialComment`: at `/*`, a block comment, or a partial comment if no `*/` follows. -/
public
theorem kind_element?_blockComment {w} (h : toList s = '/' :: '*' :: w) :
    (element? header s).map Element.kind =
      some (if (BlockComment.afterClose w).isSome then .blockComment else .partialComment) :=
  match hb : Lexer.blockComment.lexeme? s with
  | some b =>
    let ⟨_, ⟨s', rfl, hs'⟩, e⟩ := b.longest.sound_some
    have hw : w = s' ++ '*' :: '/' :: toList b.after :=
      (List.cons.inj (List.cons.inj (h.symm.trans e)).right).right.trans (List.append_assoc ..)
    have ha : BlockComment.afterClose w = some (toList b.after) := hw ▸ BlockComment.afterClose_of hs'
    by simp [element?_of_blockComment b h, Element.kind, ha]
  | none =>
    have m : MaxMunch BlockComment ('/' :: '*' :: w) none := h ▸ Lexer.blockComment.lexeme?_eq_none hb
    have ha : BlockComment.afterClose w = none := match e : BlockComment.afterClose w with
      | none => rfl
      | some r => let ⟨_, hp, e⟩ := (BlockComment.munch_afterClose w).sound r e; nomatch m.max_none hp e
    by simp [element?_of_partialComment h hb, ha]

/-- **DD 6.4.9p2** `Behavior.commentPrecedence`: at `//`, a line comment. -/
public
theorem kind_element?_lineComment {w} (h : toList s = '/' :: '/' :: w) :
    (element? header s).map Element.kind = some .lineComment :=
  let ⟨x, _⟩ := Lexer.lineComment.lexeme?_longest (origin := s) (k := 2)
    (h ▸ Nat.le_add_left 2 w.length) (h ▸ ⟨[], rfl, nofun⟩)
  by simp [element?_of_lineComment x h, Element.kind]

/-- The scanner never stops early: after white space, there is a lexeme unless at the end. -/
public
theorem isSome_element? {c w} (h : toList s = c :: w) (hc : ¬WhiteSpace c) : (element? header s).isSome :=
  have token (hn : c = '/' → w.head? ≠ some '*' ∧ w.head? ≠ some '/') : (element? header s).isSome :=
    let ⟨t, ht, _⟩ := (Lexer.preprocessingToken header).lexeme?_longest (origin := s) (k := 1)
      (h ▸ w.length.succ_pos) (h ▸ PreprocessingToken.single hc)
    have ht := (Lexer.preprocessingToken.lexeme?_eq header s).trans ht
    element?_eq_ppToken? h hn ▸ isSome_ppToken? (Option.isSome_iff_exists.mpr ⟨t, ht⟩)
  if h₁ : c = '/' then match c, w, h₁, h with
    | _, [], _, _ => token fun _ => ⟨nofun, nofun⟩
    | _, d :: _, rfl, h =>
      if h₂ : d = '*' then of_kind $ kind_element?_blockComment $ h₂ ▸ h
      else if h₃ : d = '/' then of_kind $ kind_element?_lineComment $ h₃ ▸ h
      else token fun _ => ⟨h₂ ∘ Option.some.inj, h₃ ∘ Option.some.inj⟩
  else token (nomatch h₁ ·)
where
  of_kind {o : Option (Element header s)} {k} (h : o.map Element.kind = some k) : o.isSome :=
    Option.isSome_map.symm.trans (congrArg Option.isSome h)

/-- The white space read is as much as there is: no white-space character follows it. -/
public
theorem Step.not_whiteSpace (x : Step header s) {c w} (h : toList x.space.after = c :: w) :
    ¬WhiteSpace c := fun hc =>
  have hs : WhiteSpaces (x.space.text ++ [c]) :=
    List.forall_mem_append.mpr ⟨x.space.take_offset, List.forall_mem_singleton.mpr hc⟩
  have e :=
    calc toList s
     _ = x.space.text ++ toList x.space.after := x.space.text_append.symm
     _ = x.space.text ++ c :: w := congrArg (x.space.text ++ ·) h
     _ = x.space.text ++ [c] ++ w := (List.append_assoc x.space.text [c] w).symm
  have : (c :: w).length ≤ w.length := h ▸ (x.space.longest.max_some hs e).length_le
  Nat.not_succ_le_self w.length this

/-- `step` reads a lexeme after the white space, unless at the end. -/
public
theorem element_eq_none_iff :
    (step header s).element = none ↔ toList (step header s).space.after = [] where
  mp e := match h : toList (step header s).space.after with
    | [] => rfl
    | _ :: _ =>
      nomatch (congrArg Option.isSome e).symm.trans (isSome_element? h ((step header s).not_whiteSpace h))
  mpr h := element?_nil h

/-- The white space and the lexeme, then what follows them: all of `s` again. -/
public
theorem Step.text_append (x : Step header s) {l} (_ : x.element = some l) :
    x.space.text ++ l.text ++ toList l.after = toList s :=
  calc x.space.text ++ l.text ++ toList l.after
   _ = x.space.text ++ (l.text ++ toList l.after) := List.append_assoc ..
   _ = x.space.text ++ toList x.space.after := congrArg (x.space.text ++ ·) l.text_append
   _ = toList s := x.space.text_append

end

/-! ## Header names with undefined behavior -/

/-- `comment` finds `//` or `/*`. -/
theorem comment_iff : ∀ s : List Char,
    Element.headerNameUndefined.comment s = true ↔ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s
  | [] => by simp [Element.headerNameUndefined.comment]
  | [_] => by simp [Element.headerNameUndefined.comment, List.infix_cons_iff]
  | a :: b :: t => by
    have ih := comment_iff (b :: t)
    grind [Element.headerNameUndefined.comment, List.infix_cons_iff]

/-- **UB 6.4.7p3** `Behavior.headerNameCharacters`, in angle brackets: `'`, `\`, `"`, `//` or `/*`
between them. -/
public
theorem headerNameUndefined_angle (s : List Char) :
    Element.headerNameUndefined ('<' :: (s ++ ['>'])) = true ↔
      '\'' ∈ s ∨ '\\' ∈ s ∨ '"' ∈ s ∨ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  simp [Element.headerNameUndefined, comment_iff, or_assoc]

/-- **UB 6.4.7p3** `Behavior.headerNameCharacters`, in quotes: `'`, `\`, `//` or `/*` between
them. -/
public
theorem headerNameUndefined_quote (s : List Char) :
    Element.headerNameUndefined ('"' :: (s ++ ['"'])) = true ↔
      '\'' ∈ s ∨ '\\' ∈ s ∨ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  simp [Element.headerNameUndefined, comment_iff, or_assoc]

end FiniteStream
