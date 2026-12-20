module

public import C17.Impl.Scanner
import C17.Proof.PreprocessingToken

/-! # What phase 3 reads

`step` reads white space, then a comment or a preprocessing token: what it returns at the end and
at white space, comments before the `/` punctuator, a lexeme after white space unless at the end,
and the pieces concatenated give back the input. -/

namespace FiniteStream

variable {ρ : Type} [FiniteStream ρ Char]

/-! ## What `step` reads -/

/-- No preprocessing token starts with white space. -/
theorem first_disjoint_whiteSpace : ∀ header,
    CharSet.Disjoint (Lexer.preprocessingToken header).first (CharClass.ranges WhiteSpace)
  | false => by decide
  | true => by decide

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
  (element?_eq_ppToken? h fun e => absurd (Eq.subst (motive := WhiteSpace) e hc) (by decide)).trans
    (ppToken?_eq_none (match e : Lexer.preprocessingToken.lexeme? header s with
      | none => rfl
      | some x =>
        have hx (n) (hk : x.offset = n) : PreprocessingToken header ((toList s).take n) :=
          Eq.subst (motive := fun n => PreprocessingToken header ((toList s).take n)) hk
            x.take_offset
        match hk : x.offset with
        | 0 => (PreprocessingToken.not_nil (hx 0 hk)).elim
        | k + 1 =>
          have hx' : PreprocessingToken header (c :: w.take k) :=
            Eq.subst (motive := fun l => PreprocessingToken header (l.take (k + 1))) h (hx _ hk)
          (CharSet.Disjoint.elim (first_disjoint_whiteSpace header)
            ((Lexer.preprocessingToken header).first_ok hx') (CharClass.mem c hc)).elim))

/-- **DD 6.4.9p1** `Behavior.commentPrecedence`, **UB 5.1.1.2p1, phase 3**
`Behavior.partialComment`: at `/*`, a block comment, or a partial comment if no `*/` follows. -/
public
theorem kind_element?_blockComment {w} (h : toList s = '/' :: '*' :: w) :
    (element? header s).map Element.kind =
      some (if (BlockComment.afterClose w).isSome then .blockComment else .partialComment) :=
  match hb : Lexer.blockComment.lexeme? s with
  | some b =>
    match b.longest.sound_some with
    | ⟨_, ⟨s', rfl, hs'⟩, ep⟩ =>
      have hw : w = s' ++ '*' :: '/' :: toList b.after :=
        (List.cons.inj (List.cons.inj (h.symm.trans ep)).2).2.trans (List.append_assoc ..)
      have ha : BlockComment.afterClose w = some (toList b.after) :=
        Eq.subst (motive := fun l => BlockComment.afterClose l = _) hw.symm
          (BlockComment.afterClose_of hs')
      by simp [element?_of_blockComment b h, Element.kind, ha]
  | none =>
    have m := Eq.subst (motive := fun l => MaxMunch BlockComment l none) h
      (Lexer.blockComment.lexeme?_eq_none hb)
    have ha : BlockComment.afterClose w = none := match e : BlockComment.afterClose w with
      | none => rfl
      | some r => match (BlockComment.munch_afterClose w).sound r e with
        | ⟨_, hp, ep⟩ => (m.max_none hp ep).elim
    by simp [element?_of_partialComment h hb, ha]

/-- **DD 6.4.9p2** `Behavior.commentPrecedence`: at `//`, a line comment. -/
public
theorem kind_element?_lineComment {w} (h : toList s = '/' :: '/' :: w) :
    (element? header s).map Element.kind = some .lineComment :=
  match Lexer.lineComment.lexeme?_longest (k := 2)
      (Eq.subst (motive := fun l => 2 ≤ l.length) h.symm (Nat.le_add_left 2 w.length))
      (Eq.subst (motive := fun l => LineComment (l.take 2)) h.symm ⟨[], rfl, nofun⟩) with
  | ⟨x, hx, _⟩ => by simp [element?_of_lineComment x h, Element.kind]

/-- The scanner never stops early: after white space, there is a lexeme unless at the end. -/
public
theorem isSome_element? {c w} (h : toList s = c :: w) (hc : ¬WhiteSpace c) :
    (element? header s).isSome :=
  have hpp (hn : c = '/' → w.head? ≠ some '*' ∧ w.head? ≠ some '/') :
      (element? header s).isSome :=
    Eq.subst (motive := fun o : Option (Element header s) => o.isSome = true)
      (element?_eq_ppToken? h hn).symm
      (isSome_ppToken? (Lexer.preprocessingToken.lexeme?_isSome header s h hc))
  if h1 : c = '/' then
    match w, h with
    | d :: t, h =>
      have h' : toList s = '/' :: d :: t :=
        Eq.subst (motive := fun x => toList s = x :: d :: t) h1 h
      if hd : d = '*' then
        (Option.isSome_map (f := Element.kind)).symm.trans (congrArg Option.isSome
          (kind_element?_blockComment
            (Eq.subst (motive := fun x => toList s = '/' :: x :: t) hd h')))
      else if hd' : d = '/' then
        (Option.isSome_map (f := Element.kind)).symm.trans (congrArg Option.isSome
          (kind_element?_lineComment
            (Eq.subst (motive := fun x => toList s = '/' :: x :: t) hd' h')))
      else hpp fun _ => ⟨fun e => hd (Option.some.inj e), fun e => hd' (Option.some.inj e)⟩
    | [], _ => hpp fun _ => ⟨nofun, nofun⟩
  else hpp fun e => absurd e h1

/-- The white space read is as much as there is: no white-space character follows it. -/
public
theorem Step.not_whiteSpace (x : Step header s) {c w} (h : toList x.space.after = c :: w) :
    ¬WhiteSpace c := fun hc =>
  have hs : WhiteSpaces (x.space.text ++ [c]) := fun d hd =>
    (List.mem_append.mp hd).elim (x.space.take_offset d) fun hd =>
      Eq.subst (motive := WhiteSpace) (List.eq_of_mem_singleton hd).symm hc
  have e :=
    calc toList s
     _ = x.space.text ++ toList x.space.after := x.space.text_append.symm
     _ = x.space.text ++ c :: w := congrArg (x.space.text ++ ·) h
     _ = x.space.text ++ [c] ++ w := (List.append_assoc x.space.text [c] w).symm
  have hl := (x.space.longest.max_some hs e).length_le
  Nat.not_succ_le_self w.length (Eq.subst (motive := fun l => l.length ≤ w.length) h hl)

/-- `step` reads a lexeme after the white space, unless at the end. -/
public
theorem element_eq_none_iff :
    (step header s).element = none ↔ toList (step header s).space.after = [] where
  mp e := match h : toList (step header s).space.after with
    | [] => rfl
    | _ :: _ => nomatch (Eq.subst (motive := fun o => o.isSome = true) e
        (isSome_element? (header := header) h ((step header s).not_whiteSpace h)))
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

/-- `Element.headerNameUndefined.comment` computes the same predicate as zipping with `tail`. -/
public
theorem comment_eq_any_zip_tail : ∀ s : List Char,
    Element.headerNameUndefined.comment s =
      (s.zip s.tail).any fun (a, b) => a == '/' && (b == '/' || b == '*')
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp [Element.headerNameUndefined.comment, comment_eq_any_zip_tail (b :: t)]

/-- Whether `x` and then a character satisfying `p` occur together in `s`. -/
public
theorem any_zip_tail (x : Char) (p : Char → Bool) : ∀ s : List Char,
    (s.zip s.tail).any (fun (a, b) => a == x && p b) = true ↔ ∃ y, p y ∧ [x, y] <:+: s
  | [] => by simp
  | [_] => by simp [List.infix_cons_iff]
  | a :: b :: t =>
    have ih := any_zip_tail x p (b :: t)
    ⟨fun h => match (Bool.or_eq_true ..).mp h with
      | .inl h => match (Bool.and_eq_true ..).mp h with
        | ⟨ha, hb⟩ => ⟨b, hb, Eq.subst (motive := fun d => [d, b] <:+: a :: b :: t)
            (beq_iff_eq.mp ha) (List.prefix_iff_eq_take.mpr rfl).isInfix⟩
      | .inr h => match ih.mp h with
        | ⟨y, hy, hi⟩ => ⟨y, hy, hi.trans (List.suffix_cons _ _).isInfix⟩,
     fun ⟨y, hy, hi⟩ => (List.infix_cons_iff.mp hi).elim
       (fun hp => match List.cons_prefix_cons.mp hp with
         | ⟨e₁, hp⟩ => (Bool.or_eq_true ..).mpr (.inl ((Bool.and_eq_true ..).mpr
            ⟨beq_iff_eq.mpr e₁.symm, Eq.subst (motive := fun d => p d = true)
              (List.cons_prefix_cons.mp hp).1 hy⟩)))
       (fun hi => (Bool.or_eq_true ..).mpr (.inr (ih.mpr ⟨y, hy, hi⟩)))⟩

/-- `comment` finds `//` or `/*`. -/
public
theorem comment_iff (s : List Char) :
    Element.headerNameUndefined.comment s = true ↔ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s :=
  (comment_eq_any_zip_tail s ▸ any_zip_tail '/' (fun b => b == '/' || b == '*') s).trans
    ⟨fun ⟨_, hy, h⟩ => ((Bool.or_eq_true ..).mp hy).elim
       (fun e => .inl (Eq.subst (motive := fun c => ['/', c] <:+: s) (beq_iff_eq.mp e) h))
       (fun e => .inr (Eq.subst (motive := fun c => ['/', c] <:+: s) (beq_iff_eq.mp e) h)),
     fun | .inl h => ⟨'/', by decide, h⟩ | .inr h => ⟨'*', by decide, h⟩⟩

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
