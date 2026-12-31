module

public import C17.Impl.Scanner
import all C17.Impl.Scanner

/-! # The scanner, case by case

What `FiniteStream.element?` finds, from a lexeme and the first characters: what the fast path
(`C17.Impl.FastPath`) and the proofs about the scanner (`C17.Proof.Scanner`) use of it. -/

namespace FiniteStream

variable {ρ : Type} [FiniteStream ρ Char]

theorem ppTokenFrom?_eq (header : Bool) (s : ρ) (c : Char) (t : ρ)
    (hnext : next? s = some (c, t)) : ppTokenFrom? header s c t hnext = ppToken? header s := by
  simp [ppTokenFrom?, ppToken?, looseLiteralCold, Lexer.preprocessingToken.lexemeFrom?_eq, quote?,
    hnext]

variable {header : Bool} {s : ρ}

theorem element?_eq_slash? {t} (h : next? s = some ('/', t)) : element? header s = slash? header s t h :=
  (Option.casesEq_some h).trans (dite_eq_left rfl)

/-- **6.4p4**: elsewhere, the longest preprocessing token, or a loose literal where that token is a
quote of the last kind (**UB 6.4p3** `Behavior.quoteOther`). -/
public
theorem element?_eq_ppToken? {c w} (h : toList s = c :: w)
    (hn : c = '/' → w.head? ≠ some '*' ∧ w.head? ≠ some '/') :
    element? header s = ppToken? header s :=
  let ⟨t, ht, ht'⟩ := next?_eq_some h
  if hc : c = '/' then match c, hc, ho : next? t with
    | _, rfl, none =>
      calc element? header s
       _ = slash? header s t ht := element?_eq_slash? ht
       _ = ppTokenFrom? header s '/' t ht := Option.casesEq_none ho
       _ = ppToken? header s := ppTokenFrom?_eq ..
    | _, rfl, some (d, _) =>
      have hd : w.head? = some d := congrArg List.head? (ht'.symm.trans (toList_of_next? ho))
      calc element? header s
       _ = slash? header s t ht := element?_eq_slash? ht
       _ = if _ : d = '*' then _ else _ := Option.casesEq_some ho
       _ = if d = '/' then _ else _ := dite_eq_right ((hn rfl).left ∘ hd.trans ∘ congrArg some)
       _ = ppTokenFrom? header s '/' t ht := ite_eq_right ((hn rfl).right ∘ hd.trans ∘ congrArg some)
       _ = ppToken? header s := ppTokenFrom?_eq ..
  else
    calc element? header s
     _ = if _ : c = '/' then _ else _ := Option.casesEq_some ht
     _ = ppTokenFrom? header s c t ht := dite_eq_right hc
     _ = ppToken? header s := ppTokenFrom?_eq ..

/-- A preprocessing token that is no quote of the last kind is what `ppToken?` reads. -/
theorem ppToken?_of_lexeme (t : Lexeme (PreprocessingToken header) s) (h : (t.offset == 1 && quote? s) = false) :
    ppToken? header s = some (.ppToken t) :=
  let ⟨t', ht, _⟩ := (Lexer.preprocessingToken header).lexeme?_longest t.offset_le t.take_offset
  have ht : Lexer.preprocessingToken.lexeme? header s = some t' :=
    (Lexer.preprocessingToken.lexeme?_eq header s).trans ht
  by simp [ppToken?, ht, Subsingleton.elim t' t, h]

/-- Where a character that starts no comment and no quote begins a preprocessing token `t`, it is
the lexeme there. -/
public
theorem element?_of_ppToken (t : Lexeme (PreprocessingToken header) s) {c w} (h : toList s = c :: w)
    (hc : c ≠ '/' ∧ c ≠ '\'' ∧ c ≠ '"') : element? header s = some (.ppToken t) :=
  let ⟨_, hu, _⟩ := next?_eq_some h
  (element?_eq_ppToken? h (nomatch hc.left ·)).trans $ ppToken?_of_lexeme t $ by simp [quote?, hu, hc.right]

/-- Where a character that starts no comment begins a preprocessing token `t` longer than one
character, it is the lexeme there: a quote and what follows are read loosely only when the token
is the quote alone. -/
public
theorem element?_of_ppToken_long (t : Lexeme (PreprocessingToken header) s) {c w} (h : toList s = c :: w)
    (hc : c ≠ '/') (hl : t.offset ≠ 1) : element? header s = some (.ppToken t) :=
  (element?_eq_ppToken? h (nomatch hc ·)).trans $ ppToken?_of_lexeme t $ by simp [hl]

/-- At `//`, a line comment `t` is the lexeme there. -/
public
theorem element?_of_lineComment (t : Lexeme LineComment s) {w} (h : toList s = '/' :: '/' :: w) :
    element? header s = some (.lineComment t) :=
  let ⟨_, hu, hu'⟩ := next?_eq_some h
  let ⟨_, hv, _⟩ := next?_eq_some hu'
  let ⟨t', ht, _⟩ := Lexer.lineComment.lexeme?_longest t.offset_le t.take_offset
  calc element? header s
   _ = slash? header s _ hu := element?_eq_slash? hu
   _ = if _ : '/' = '*' then _ else _ := Option.casesEq_some hv
   _ = if '/' = '/' then _ else _ := dite_eq_right (by decide)
   _ = (lineCommentCold s).map .lineComment := ite_eq_left rfl
   _ = some (.lineComment t') := congrArg _ ht
   _ = some (.lineComment t) := Subsingleton.elim t' t ▸ rfl

/-- At `/*`, a block comment `t` is the lexeme there. -/
public
theorem element?_of_blockComment (t : Lexeme BlockComment s) {w} (h : toList s = '/' :: '*' :: w) :
    element? header s = some (.blockComment t) :=
  let ⟨_, hu, hu'⟩ := next?_eq_some h
  let ⟨_, hv, _⟩ := next?_eq_some hu'
  let ⟨t', ht, _⟩ := Lexer.blockComment.lexeme?_longest t.offset_le t.take_offset
  calc element? header s
   _ = slash? header s _ hu := element?_eq_slash? hu
   _ = if _ : '*' = '*' then _ else _ := Option.casesEq_some hv
   _ = blockOrPartial header s _ _ := dite_eq_left rfl
   _ = some (.blockComment t') := Option.casesEq_some ht
   _ = some (.blockComment t) := Subsingleton.elim t' t ▸ rfl

/-- At `/*` with no closing `*/`, a partial comment is the lexeme there. -/
public
theorem element?_of_partialComment {w} (h : toList s = '/' :: '*' :: w)
    (hb : Lexer.blockComment.lexeme? s = none) :
    (element? header s).map Element.kind = some .partialComment :=
  let ⟨_, hu, hu'⟩ := next?_eq_some h
  let ⟨_, hv, _⟩ := next?_eq_some hu'
  have :=
    calc element? header s
     _ = slash? header s _ hu := element?_eq_slash? hu
     _ = if _ : '*' = '*' then _ else _ := Option.casesEq_some hv
     _ = blockOrPartial header s _ _ := dite_eq_left rfl
     _ = some (.partialComment _) := Option.casesEq_none hb
  congrArg (Option.map Element.kind) this

end FiniteStream
