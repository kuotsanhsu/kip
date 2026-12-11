module

public import C17.Impl.Scanner
public import C17.Proof.PreprocessingToken

@[expose] public section

/-! # What phase 3 reads

`step` reads white space, then a comment or a preprocessing token: what it returns at the end and
at white space, comments before the `/` punctuator, a lexeme after white space unless at the end,
and the pieces concatenated give back the input. -/

open FiniteStream Lexer Comment

variable {ρ : Type} [FiniteStream ρ Char]

/-! ## What `step` reads -/

section
variable {header : Bool} {s : ρ}

/-- No preprocessing token at the end. -/
theorem ppLexeme?_nil (h : toList s = []) : PreprocessingToken.lexeme? header s = none :=
  match e : PreprocessingToken.lexeme? header s with
  | none => rfl
  | some t => (PreprocessingToken.not_nil (Eq.subst (motive := PreprocessingToken header)
      (by simp [Lexeme.text, h]) t.take_offset)).elim

theorem ppToken?_eq_none (h : PreprocessingToken.lexeme? header s = none) :
    ppToken? header s = none := by
  simp [ppToken?, h]

theorem isSome_ppToken? (h : (PreprocessingToken.lexeme? header s).isSome) :
    (ppToken? header s).isSome := by
  unfold ppToken?; split <;> simp_all

/-- At the end, nothing. -/
theorem element?_nil (h : toList s = []) : element? header s = none := by
  unfold element?; split
  · rfl
  · next h₁ => exact nomatch (next?_eq_none.mpr h).symm.trans h₁
  · next h₁ => exact nomatch (next?_eq_none.mpr h).symm.trans h₁

/-- At white space, nothing: no comment and no preprocessing token starts with it. -/
theorem element?_whiteSpace {c w} (h : toList s = c :: w) (hc : WhiteSpace c) :
    element? header s = none := by
  rw [element?_eq_ppToken? h fun e => by subst e; simp [WhiteSpace.iff] at hc]
  apply ppToken?_eq_none
  cases e : PreprocessingToken.lexeme? header s with
  | none => rfl
  | some x =>
    have hx : PreprocessingToken header ((toList s).take x.offset) := x.take_offset
    have hpos : 0 < x.offset := Nat.pos_of_ne_zero fun h0 =>
      PreprocessingToken.not_nil
        (Eq.subst (motive := PreprocessingToken header) (by rw [h0, List.take_zero]) hx)
    have hx' : PreprocessingToken header (c :: w.take (x.offset - 1)) :=
      Eq.subst (motive := PreprocessingToken header)
        (by rw [show x.offset = (x.offset - 1) + 1 by omega, h, List.take_succ_cons]; simp) hx
    have hd :
        CharSet.Disjoint (PreprocessingToken.lex header).first (CharClass.ranges WhiteSpace) := by
      cases header <;> decide
    exact (CharSet.Disjoint.elim hd ((PreprocessingToken.lex header).first_ok hx')
      (CharClass.mem c hc)).elim

/-- **DD 6.4.9p1** `Behavior.commentPrecedence`, **UB 5.1.1.2p1, phase 3**
`Behavior.partialComment`: at `/*`, a block comment, or a partial comment if no `*/` follows. -/
theorem kind_element?_blockComment {w} (h : toList s = '/' :: '*' :: w) :
    (element? header s).map Element.kind =
      some (if (afterClose w).isSome then .blockComment else .partialComment) := by
  obtain ⟨t, ht, ht'⟩ := next?_eq_some h
  obtain ⟨u, hu, -⟩ := next?_eq_some ht'
  unfold element?; split
  · next h₁ => exact nomatch ht.symm.trans h₁
  · next t₁ h₁ =>
    cases Option.some.inj (ht.symm.trans h₁); split
    · next u₁ h₂ =>
      split
      · next b _ =>
        obtain ⟨_, ⟨s', rfl, hs'⟩, ep⟩ := b.longest.sound_some
        simp [Element.kind, (by simpa [h] using ep : w = s' ++ '*' :: '/' :: toList b.after),
          afterClose_of hs']
      · next hb =>
        have m := Eq.subst (motive := fun l => MaxMunch BlockComment l none) h
          (blockComment.lexeme?_eq_none s hb)
        cases e : afterClose w with
        | none => rfl
        | some r =>
          obtain ⟨_, hp, ep⟩ := (munch_afterClose w).sound r e; exact (m.max_none hp ep).elim
    · next h₂ => exact nomatch hu.symm.trans h₂
    · next h₂ _ => exact absurd hu (h₂ u)
  · next _ _ _ h₁ => cases Option.some.inj (ht.symm.trans h₁); exact absurd rfl ‹_›

/-- **DD 6.4.9p2** `Behavior.commentPrecedence`: at `//`, a line comment. -/
theorem kind_element?_lineComment {w} (h : toList s = '/' :: '/' :: w) :
    (element? header s).map Element.kind = some .lineComment := by
  obtain ⟨t, ht, ht'⟩ := next?_eq_some h
  obtain ⟨u, hu, -⟩ := next?_eq_some ht'
  unfold element?; split
  · next h₁ => exact nomatch ht.symm.trans h₁
  · next t₁ h₁ =>
    cases Option.some.inj (ht.symm.trans h₁); split
    · next h₂ => exact nomatch hu.symm.trans h₂
    · obtain ⟨x, hx, -⟩ :=
        lineComment.lexeme?_longest s (k := 2) (by simp [h]) (by rw [h]; exact ⟨[], rfl, nofun⟩)
      simp [lineCommentCold, show lineComment.lexeme? s = some x from hx, Element.kind]
    · next _ h₂ => exact absurd hu (h₂ u)
  · next _ _ _ h₁ => cases Option.some.inj (ht.symm.trans h₁); exact absurd rfl ‹_›

/-- The scanner never stops early: after white space, there is a lexeme unless at the end. -/
theorem isSome_element? {c w} (h : toList s = c :: w) (hc : ¬WhiteSpace c) :
    (element? header s).isSome := by
  suffices ((element? header s).map Element.kind).isSome by simpa using this
  have hpp : (c = '/' → w.head? ≠ some '*' ∧ w.head? ≠ some '/') →
      ((element? header s).map Element.kind).isSome := fun hn => by
    rw [element?_eq_ppToken? h hn]; simpa using
      isSome_ppToken? (PreprocessingToken.lexeme?_isSome header s h hc)
  if h1 : c = '/' then
    subst h1
    match w, h with
    | '*' :: _, h => rw [kind_element?_blockComment h]; rfl
    | '/' :: _, h => rw [kind_element?_lineComment h]; rfl
    | [], h => exact hpp (by simp)
    | d :: _, h =>
      by_cases h2 : d = '*' ∨ d = '/'
      · rcases h2 with rfl | rfl
        · rw [kind_element?_blockComment h]; rfl
        · rw [kind_element?_lineComment h]; rfl
      · exact hpp fun _ =>
          ⟨fun e => h2 (.inl (Option.some.inj e)), fun e => h2 (.inr (Option.some.inj e))⟩
  else exact hpp fun e => absurd e h1

/-- The white space read is as much as there is: no white-space character follows it. -/
theorem Step.not_whiteSpace (x : Step header s) {c w} (h : toList x.space.after = c :: w) :
    ¬WhiteSpace c := fun hc => by
  have hs : WhiteSpaces (x.space.text ++ [c]) := fun d hd =>
    (List.mem_append.mp hd).elim (x.space.take_offset d) fun hd =>
      Eq.subst (motive := WhiteSpace) (List.eq_of_mem_singleton hd).symm hc
  have := (x.space.longest.max_some hs (r' := w) (by rw [← x.space.text_append, h]; simp)).length_le
  simp [h] at this; omega

/-- `step` reads a lexeme after the white space, unless at the end. -/
theorem element_eq_none_iff :
    (step header s).element = none ↔ toList (step header s).space.after = [] where
  mp e := match h : toList (step header s).space.after with
    | [] => rfl
    | _ :: _ => nomatch (Eq.subst (motive := fun o => o.isSome = true) e
        (isSome_element? (header := header) h ((step header s).not_whiteSpace h)))
  mpr h := element?_nil h

/-- The white space and the lexeme, then what follows them: all of `s` again. -/
theorem Step.text_append (x : Step header s) {l} (_ : x.element = some l) :
    x.space.text ++ l.text ++ toList l.after = toList s :=
  (List.append_assoc ..).trans <|
    (congrArg (x.space.text ++ ·) l.text_append).trans x.space.text_append

end

/-! ## Header names with undefined behavior -/

/-- Whether `x` and then a character satisfying `p` occur together in `s`, as
`Element.headerNameUndefined.comment` tests them. -/
theorem any_zip_tail (s : List Char) (x : Char) (p : Char → Bool) :
    (s.zip s.tail).any (fun (a, b) => a == x && p b) = true ↔ ∃ y, p y ∧ [x, y] <:+: s := by
  induction s with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp [List.infix_cons_iff]
    | cons b t =>
      simp only [List.tail_cons, List.zip_cons_cons, List.any_cons, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at ih ⊢
      rw [ih]
      exact ⟨fun | .inl ⟨rfl, h⟩ => ⟨b, h, (List.prefix_iff_eq_take.mpr rfl).isInfix⟩
                 | .inr ⟨y, hy, h⟩ => ⟨y, hy, h.trans (List.suffix_cons _ _).isInfix⟩,
             fun ⟨y, hy, h⟩ => (List.infix_cons_iff.mp h).elim
               (fun h => by
                 simp at h; exact .inl ⟨h.1.symm, Eq.subst (motive := fun c => p c = true) h.2 hy⟩)
               (fun h => .inr ⟨y, hy, h⟩)⟩

/-- `comment` finds `//` or `/*`. -/
theorem comment_iff (s : List Char) :
    Element.headerNameUndefined.comment s = true ↔ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  unfold Element.headerNameUndefined.comment
  rw [any_zip_tail s '/' (fun b => b == '/' || b == '*')]
  exact ⟨fun ⟨_, hy, h⟩ => (Bool.or_eq_true .. |>.mp hy).elim
           (fun e => .inl (Eq.subst (motive := fun c => ['/', c] <:+: s) (beq_iff_eq.mp e) h))
           (fun e => .inr (Eq.subst (motive := fun c => ['/', c] <:+: s) (beq_iff_eq.mp e) h)),
         fun | .inl h => ⟨'/', by decide, h⟩ | .inr h => ⟨'*', by decide, h⟩⟩

/-- **UB 6.4.7p3** `Behavior.headerNameCharacters`, in angle brackets: `'`, `\`, `"`, `//` or `/*`
between them. -/
theorem headerNameUndefined_angle (s : List Char) :
    Element.headerNameUndefined ('<' :: (s ++ ['>'])) = true ↔
      '\'' ∈ s ∨ '\\' ∈ s ∨ '"' ∈ s ∨ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  simp [Element.headerNameUndefined, comment_iff, or_assoc]

/-- **UB 6.4.7p3** `Behavior.headerNameCharacters`, in quotes: `'`, `\`, `//` or `/*` between
them. -/
theorem headerNameUndefined_quote (s : List Char) :
    Element.headerNameUndefined ('"' :: (s ++ ['"'])) = true ↔
      '\'' ∈ s ∨ '\\' ∈ s ∨ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  simp [Element.headerNameUndefined, comment_iff, or_assoc]
