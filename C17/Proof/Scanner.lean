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

theorem ppLexeme?_nil (h : toList s = []) : PreprocessingToken.lexeme? header s = none := by
  cases e : PreprocessingToken.lexeme? header s with
  | none => rfl
  | some t =>
    have : PreprocessingToken header ((toList s).take t.offset) := t.take_offset
    rw [h, List.take_nil] at this
    exact (PreprocessingToken.not_nil this).elim

theorem ppToken?_eq_none (h : PreprocessingToken.lexeme? header s = none) : ppToken? header s = none := by
  simp [ppToken?, h]

theorem isSome_ppToken? (h : (PreprocessingToken.lexeme? header s).isSome) :
    (ppToken? header s).isSome := by
  unfold ppToken?
  split <;> simp_all

theorem element?_nil (h : toList s = []) : element? header s = none := by
  have hn := next?_eq_none.mpr h
  unfold element?
  split
  next t h' => simp_all
  next => exact ppToken?_eq_none (ppLexeme?_nil h)

theorem element?_whiteSpace {c w} (h : toList s = c :: w) (hc : WhiteSpace c) :
    element? header s = none := by
  obtain ⟨t, ht, -⟩ := next?_eq_some h
  have hnone : PreprocessingToken.lexeme? header s = none := by
    cases e : PreprocessingToken.lexeme? header s with
    | none => rfl
    | some x =>
      have hx : PreprocessingToken header ((toList s).take x.offset) := x.take_offset
      have hpos : 0 < x.offset := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, List.take_zero] at hx; exact PreprocessingToken.not_nil hx
      obtain ⟨k, hk⟩ : ∃ k, x.offset = k + 1 := ⟨x.offset - 1, by omega⟩
      rw [hk, h, List.take_succ_cons] at hx
      have hd : CharSet.Disjoint (PreprocessingToken.lex header).first (CharClass.ranges WhiteSpace) := by
        cases header <;> decide
      exact (CharSet.Disjoint.elim hd ((PreprocessingToken.lex header).first_ok hx)
        (CharClass.mem c hc)).elim
  unfold element?
  split
  next t' h' => rw [ht] at h'; cases h'; simp [WhiteSpace.iff] at hc
  next => exact ppToken?_eq_none hnone

end

section
variable {header : Bool} {s : ρ}

/-- **DD 6.4.9p1** `Behavior.commentPrecedence`, **UB 5.1.1.2p1, phase 3**
`Behavior.partialComment`: at `/*`, a block comment, or a partial comment if no `*/` follows. -/
theorem kind_element?_blockComment {w} (h : toList s = '/' :: '*' :: w) :
    (element? header s).map Element.kind =
      some (if (afterClose w).isSome then .blockComment else .partialComment) := by
  obtain ⟨t, ht, ht'⟩ := next?_eq_some h
  obtain ⟨u, hu, -⟩ := next?_eq_some ht'
  unfold element?
  split
  next t₁ h₁ =>
    rw [ht] at h₁; cases h₁
    split
    next u₁ h₂ =>
      split
      next b hb =>
        obtain ⟨_, ⟨s', rfl, hs'⟩, ep⟩ := b.longest.sound_some
        rw [h] at ep
        have : w = s' ++ '*' :: '/' :: toList b.after := by simpa using ep
        simp [Element.kind, this, afterClose_of hs']
      next hb =>
        have m := blockComment.lexeme?_eq_none s hb
        rw [h] at m
        cases e : afterClose w with
        | none => rfl
        | some r =>
          obtain ⟨_, hp, ep⟩ := (munch_afterClose w).sound r e
          exact (m.max_none hp ep).elim
    next h₂ => rw [hu] at h₂; cases h₂
    next => simp_all
  next h₁ => exact absurd ht (h₁ t)

/-- **DD 6.4.9p2** `Behavior.commentPrecedence`: at `//`, a line comment. -/
theorem kind_element?_lineComment {w} (h : toList s = '/' :: '/' :: w) :
    (element? header s).map Element.kind = some .lineComment := by
  obtain ⟨t, ht, ht'⟩ := next?_eq_some h
  obtain ⟨u, hu, -⟩ := next?_eq_some ht'
  unfold element?
  split
  next t₁ h₁ =>
    rw [ht] at h₁; cases h₁
    split
    next u₁ h₂ => rw [hu] at h₂; cases h₂
    next h₂ =>
      obtain ⟨x, hx, -⟩ := lineComment.lexeme?_longest s (k := 2) (by simp [h])
        (by rw [h]; exact ⟨[], rfl, nofun⟩)
      simp [show lineComment.lexeme? s = some x from hx, Element.kind]
    next => simp_all
  next h₁ => exact absurd ht (h₁ t)

/-- The scanner never stops early: after white space, there is a lexeme unless at the end. -/
theorem isSome_element? {c w} (h : toList s = c :: w) (hc : ¬WhiteSpace c) :
    (element? header s).isSome := by
  suffices ((element? header s).map Element.kind).isSome by simpa using this
  by_cases hb : c = '/' ∧ w.head? = some '*'
  · obtain ⟨rfl, hw⟩ := hb
    cases w with
    | nil => simp at hw
    | cons d w => obtain rfl : d = '*' := by simpa using hw
                  rw [kind_element?_blockComment h]; rfl
  by_cases hl : c = '/' ∧ w.head? = some '/'
  · obtain ⟨rfl, hw⟩ := hl
    cases w with
    | nil => simp at hw
    | cons d w => obtain rfl : d = '/' := by simpa using hw
                  rw [kind_element?_lineComment h]; rfl
  rw [element?_eq_ppToken? h (fun e => ⟨fun h' => hb ⟨e, h'⟩, fun h' => hl ⟨e, h'⟩⟩)]
  simpa using isSome_ppToken? (PreprocessingToken.lexeme?_isSome header s h hc)

/-- The white space read is as much as there is: no white-space character follows it. -/
theorem Step.not_whiteSpace (x : Step header s) {c w} (h : toList x.space.after = c :: w) :
    ¬WhiteSpace c := fun hc => by
  have hs : WhiteSpaces (x.space.text ++ [c]) := fun d hd =>
    (List.mem_append.mp hd).elim (x.space.take_offset d) fun hd => List.eq_of_mem_singleton hd ▸ hc
  have := (x.space.longest.max_some hs (r' := w) (by rw [← x.space.text_append, h]; simp)).length_le
  simp [h] at this
  omega

/-- `step` reads a lexeme after the white space, unless at the end. -/
theorem element_eq_none_iff : (step header s).element = none ↔ toList (step header s).space.after = [] where
  mp e := by
    cases h : toList (step header s).space.after with
    | nil => rfl
    | cons c w =>
      have := isSome_element? (header := header) h ((step header s).not_whiteSpace h)
      simp_all [step]
  mpr h := element?_nil h

/-- The white space and the lexeme, then what follows them: all of `s` again. -/
theorem Step.text_append (x : Step header s) {l} (_ : x.element = some l) :
    x.space.text ++ l.text ++ toList l.after = toList s := by
  rw [List.append_assoc, l.text_append, x.space.text_append]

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
      simp only [List.tail_cons] at ih ⊢
      rw [List.zip_cons_cons, List.any_cons, Bool.or_eq_true, ih]
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨y, hy, h⟩)
        · exact ⟨b, h, (List.prefix_iff_eq_take.mpr rfl).isInfix⟩
        · exact ⟨y, hy, h.trans (List.suffix_cons _ _).isInfix⟩
      · rintro ⟨y, hy, h⟩
        rcases List.infix_cons_iff.mp h with h | h
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, hy⟩
        · exact .inr ⟨y, hy, h⟩

theorem comment_iff (s : List Char) :
    Element.headerNameUndefined.comment s = true ↔ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  unfold Element.headerNameUndefined.comment
  rw [any_zip_tail s '/' (fun b => b == '/' || b == '*')]
  constructor
  · rintro ⟨y, hy, h⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hy
    rcases hy with rfl | rfl
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨'/', by simp, h⟩
    · exact ⟨'*', by simp, h⟩

/-- **UB 6.4.7p3** `Behavior.headerNameCharacters`, in angle brackets: `'`, `\`, `"`, `//` or `/*`
between them. -/
theorem headerNameUndefined_angle (s : List Char) :
    Element.headerNameUndefined ('<' :: (s ++ ['>'])) = true ↔
      '\'' ∈ s ∨ '\\' ∈ s ∨ '"' ∈ s ∨ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  simp [Element.headerNameUndefined, comment_iff, or_assoc]

/-- **UB 6.4.7p3** `Behavior.headerNameCharacters`, in quotes: `'`, `\`, `//` or `/*` between them. -/
theorem headerNameUndefined_quote (s : List Char) :
    Element.headerNameUndefined ('"' :: (s ++ ['"'])) = true ↔
      '\'' ∈ s ∨ '\\' ∈ s ∨ ['/', '/'] <:+: s ∨ ['/', '*'] <:+: s := by
  simp [Element.headerNameUndefined, comment_iff, or_assoc]
