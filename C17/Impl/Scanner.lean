module

public import C17.Spec.Behavior
public import C17.Impl.CommentLexer
public import C17.Impl.PreprocessingTokenLexer

@[expose] public section

/-! # Translation phase 3 (5.1.1.2)

Phase 3 decomposes logical source lines into preprocessing tokens and white space, comments
included (5.1.1.2p1, phase 3). `step` reads one piece of it: the white space, as much as there
is, then the comment or preprocessing token after it. Each comes as a `Lexeme`: where it starts, how
long it is, what follows it, and the proof that it is the longest of its kind there. Run over a
stream of `Loc`ations, every position also carries its line, counted from 0 (`Loc.startLoc`).

* **DD 6.4.9p1–2, 6.4p4** `Behavior.commentPrecedence`: at a lexeme, `/*` begins a block comment
  and `//` a line comment, though `/` is a punctuator (`kind_element?_blockComment` and its kin).
* **UB 5.1.1.2p1, phase 3** `Behavior.partialComment`: a `/*` with no `*/` after it is a partial
  comment, to the end.
* **ID 5.1.1.2p1, phase 3** `Behavior.whiteSpaceRetained`, **DD** `Behavior.whiteSpaceRuns`: the
  white space before each lexeme is kept as one run, with its position and length.
* **ID 6.4p4** `Behavior.headerContext`: whoever calls `step` says whether header names are
  recognized.
* **UB 6.4p3** `Behavior.quoteOther`: a `'` or `"` that is a preprocessing token of the last kind
  is read with what follows it as a `LooseLiteral`, as Clang and GCC read literals. Read as a
  one-character token, a line of unmatched quotes such as `'\'\'\'…` made every quote scan the rest
  of the line again, which took time quadratic in the length of the line. -/

/-! ## Literals read loosely -/

/-- A character of a literal read loosely: one of `p`, or `\` and any character but new-line. -/
def LooseChar (p : Char → Prop) (w : List Char) : Prop :=
  Single p w ∨ ∃ c, c ≠ '\n' ∧ w = ['\\', c]

/-- The quote `q`, characters of `p` read loosely, then `q` again if it is there. -/
def Loose (q : Char) (p : Char → Prop) (w : List Char) : Prop :=
  ∃ s e, w = q :: (s ++ e) ∧ Star (LooseChar p) s ∧ (e = [q] ∨ e = [])

/-- **UB 6.4p3** `Behavior.quoteOther`: a `'` or `"` that is a preprocessing token of the last
kind, read with what follows it as Clang and GCC read a literal: up to the same quote, a backslash
taking the character after it, or else up to the end of the line. So `'\q'`
(`Behavior.invalidEscape`) and `''` are read whole, and `'abc` runs to the end of its line. -/
def LooseLiteral (w : List Char) : Prop := Loose '\'' CPlain w ∨ Loose '"' SPlain w

/-- Any character, to read to the end. -/
def AnyChar (_ : Char) : Prop := True

instance : DecidablePred AnyChar := fun _ => inferInstanceAs (Decidable True)
instance : CharClass AnyChar := ⟨CharSet.univ, fun c _ => CharSet.mem_univ c⟩

namespace FiniteStream.Lexer

namespace looseLiteral

/-- `\` and any character but new-line. -/
abbrev escape := (eq '\\').seq (sat NotNewLine)

theorem char_iff {p : Char → Prop} {w} : (Single p w ∨ escape.Lang w) ↔ LooseChar p w where
  mp h := match w, h with
    | _, .inl h => .inl h
    | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨c, hc, rfl⟩, rfl⟩ => .inr ⟨c, hc, rfl⟩
  mpr h := match w, h with
    | _, .inl h => .inl h
    | _, .inr ⟨c, hc, rfl⟩ => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨c, hc, rfl⟩, rfl⟩

/-- `escape.runN`, named so that it specializes once per stream type for both quotes. -/
@[specialize] def escapeRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  escape.runN s n

/-- `Loose q p`, its characters read by `starOr`. -/
@[inline] def loose (q : Char) (p : Char → Prop) [DecidablePred p] [CharClass p]
    (hd : (sat p).first.Disjoint escape.first := by decide)
    (hff : ((sat p).orElse escape rfl hd).follow.Disjoint
      ((sat p).orElse escape rfl hd).first := by decide)
    (hq : (starOr p (· == '\\') escape rfl (fun _ hc => hc.singletons (· == '\\')) hd
        hff).follow.Disjoint
      (eq q |>.opt rfl).first := by decide) :
    Lexer (Loose q p) :=
  let body := (starOr p (· == '\\') escape rfl (fun _ hc => hc.singletons (· == '\\')) hd hff
    (gRun := escapeRunN)).subst fun _ => Star.congr fun _ => char_iff
  ((eq q).seq (body.seq ((eq q).opt rfl) hq) rfl).subst fun w =>
    { mp h := match w, h with
        | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inl ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ =>
          ⟨s, _, rfl, hs, .inl rfl⟩
        | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inr rfl, rfl⟩, rfl⟩ => ⟨s, _, rfl, hs, .inr rfl⟩
      mpr h := match w, h with
        | _, ⟨s, _, rfl, hs, .inl rfl⟩ =>
          ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inl ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
        | _, ⟨s, _, rfl, hs, .inr rfl⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inr rfl, rfl⟩, rfl⟩ }

end looseLiteral

/-- Literals read loosely. -/
@[inline] def looseLiteral : Lexer LooseLiteral :=
  (looseLiteral.loose '\'' CPlain).orElse (looseLiteral.loose '"' SPlain)

/-- Everything to the end. -/
@[inline] def rest : Lexer fun w => ∀ c ∈ w, AnyChar c := star AnyChar

end FiniteStream.Lexer

namespace FiniteStream

variable {ρ : Type} [FiniteStream ρ Char]

/-! ## Lexemes -/

/-- What follows white space in phase 3. -/
inductive Element (header : Bool) (origin : ρ) where
  /-- A block comment (6.4.9p1); phase 3 replaces it by one space. -/
  | blockComment (t : Lexeme BlockComment origin)
  /-- A line comment (6.4.9p2); phase 3 replaces it by one space. -/
  | lineComment (t : Lexeme LineComment origin)
  /-- **UB 5.1.1.2p1, phase 3** `Behavior.partialComment`: a comment that runs to the end. -/
  | partialComment (t : Lexeme PartialComment origin)
  /-- A preprocessing token (6.4p4). -/
  | ppToken (t : Lexeme (PreprocessingToken header) origin)
  /-- **UB 6.4p3** `Behavior.quoteOther`: a quote of the last kind and what follows it. -/
  | looseLiteral (t : Lexeme LooseLiteral origin)

namespace Element

/-- The kinds of `Element`. -/
inductive Kind where
  | blockComment | lineComment | partialComment | ppToken | looseLiteral
  deriving DecidableEq, Repr

variable {header : Bool} {origin : ρ}

@[inline] def kind : Element header origin → Kind
  | blockComment _ => .blockComment | lineComment _ => .lineComment
  | partialComment _ => .partialComment | ppToken _ => .ppToken | looseLiteral _ => .looseLiteral

/-- The kind as `--dump` prints it. -/
def Kind.name : Kind → String
  | .blockComment => "block" | .lineComment => "line" | .partialComment => "partial"
  | .ppToken => "pp-token" | .looseLiteral => "loose"

/-- Whether the lexeme is, or starts with, a preprocessing token. -/
def Kind.isPPToken : Kind → Bool | .ppToken | .looseLiteral => true | _ => false

/-- Just past the lexeme, at an offset from `origin` that is its length. -/
@[inline] def toPos : Element header origin → Pos origin
  | blockComment t | lineComment t | partialComment t | ppToken t | looseLiteral t => t.toPos

abbrev after (x : Element header origin) : ρ := x.toPos.after
abbrev length (x : Element header origin) : Nat := x.toPos.offset
abbrev text (x : Element header origin) : List Char := (toList origin).take x.length

theorem text_append : (x : Element header origin) → x.text ++ toList x.after = toList origin
  | blockComment t | lineComment t | partialComment t | ppToken t | looseLiteral t => t.text_append

/-- The characters of the lexeme, read from `origin` again. -/
@[inline] def read (x : Element header origin) : List Char := FiniteStream.read origin x.length

/-- Whether a header name has a character or comment start that makes it undefined: **UB 6.4.7p3**
`Behavior.headerNameCharacters`. -/
def headerNameUndefined (w : List Char) : Bool :=
  match w.head?, w.drop 1 |>.dropLast with
  | some '<', s => s.contains '\'' || s.contains '\\' || s.contains '"' || comment s
  | some '"', s => s.contains '\'' || s.contains '\\' || comment s
  | _, _ => false
where comment (s : List Char) : Bool :=
  (s.zip s.tail).any fun (a, b) => a == '/' && (b == '/' || b == '*')

/-- Whether `w` is a header name that `headerNameUndefined` makes undefined. Kept a call: header
names are rare, and the scan loops that ask, one copy for each stream type, stay small without a
copy of the header-name lexer in each. -/
@[noinline] def headerNameCharacters (w : List Char) : Bool :=
  Lexer.headerName.accepts w && headerNameUndefined w

/-- The undefined behavior a lexeme shows by itself. Not `Behavior.nonBasicCharacter`, which
depends on phase 7, nor `Behavior.ucnInIdentifier`, which needs Annex D. -/
@[inline] def undefined (x : Element header origin) : List Behavior :=
  match x with
  | partialComment _ => [.partialComment]
  | looseLiteral _ => [.quoteOther]
  | ppToken _ =>
    if header && headerNameCharacters x.read then [.headerNameCharacters] else []
  | _ => []

end Element

/-- A partial comment, if `origin` is one: everything to the end. -/
@[specialize] def partialComment (origin : ρ) (h : PartialComment (toList origin)) :
    Lexeme PartialComment origin :=
  let t := Lexer.rest.lexemeOfEmpty nofun origin
  have e : toList t.after = [] :=
    List.suffix_nil.mp (t.longest.max_some (fun _ _ => trivial) (List.append_nil _).symm)
  ⟨t.toPos,
    Eq.subst (motive := fun r => MaxMunch PartialComment _ (some r)) e.symm (MaxMunch.whole h)⟩

/-- Whether `s` starts with a quote. -/
@[inline] def quote? (s : ρ) : Bool :=
  match next? s with
  | some (c, _) => c == '\'' || c == '"'
  | none => false

/-- The preprocessing token at `s`, but a quote of the last kind is read with what follows it as a
`LooseLiteral`: **UB 6.4p3** `Behavior.quoteOther`. (A token of one character that starts with a
quote is of the last kind: character constants and string literals take two at least.) -/
@[specialize] def ppToken? (header : Bool) (s : ρ) : Option (Element header s) :=
  match Lexer.preprocessingToken.lexeme? header s with
  | none => none
  | some t => some <|
    if t.offset == 1 && quote? s then
      ((Lexer.looseLiteral.lexeme? s).map .looseLiteral).getD (.ppToken t)
    else .ppToken t

/-- `looseLiteral.lexeme?`, kept a call: loose literals are rare, and the loop that calls this stays
small without a copy of the lexer inside it. -/
@[noinline, specialize] def looseLiteralCold (s : ρ) : Option (Lexeme LooseLiteral s) :=
  Lexer.looseLiteral.lexeme? s
/-- `lineComment.lexeme?`, kept a call, for the same reason. -/
@[noinline, specialize] def lineCommentCold (s : ρ) : Option (Lexeme LineComment s) :=
  Lexer.lineComment.lexeme? s

/-- `ppToken?` for a caller that has read the first character, `c`, with `t` after it. -/
@[specialize] def ppTokenFrom? (header : Bool) (s : ρ) (c : Char) (t : ρ)
    (hnext : next? s = some (c, t)) : Option (Element header s) :=
  match Lexer.preprocessingToken.lexemeFrom? header s c t hnext with
  | none => none
  | some tok => some <|
    if tok.offset == 1 && (c == '\'' || c == '"') then
      ((looseLiteralCold s).map .looseLiteral).getD (.ppToken tok)
    else .ppToken tok

theorem ppTokenFrom?_eq (header : Bool) (s : ρ) (c : Char) (t : ρ)
    (hnext : next? s = some (c, t)) : ppTokenFrom? header s c t hnext = ppToken? header s := by
  simp [ppTokenFrom?, ppToken?, looseLiteralCold, Lexer.preprocessingToken.lexemeFrom?_eq, quote?,
    hnext]

/-- What `/*` at `s` starts: a block comment, or else a partial comment. -/
@[specialize] def blockOrPartial (header : Bool) (s u : ρ)
    (e : toList s = '/' :: '*' :: toList u) : Option (Element header s) :=
  (Lexer.blockComment.lexeme? s).casesEq rfl
    (fun hb => some (.partialComment (partialComment s (Eq.subst (motive := PartialComment) e.symm
      (PartialComment.of_none (Eq.subst (motive := fun l => MaxMunch BlockComment l none) e
        (Lexer.blockComment.lexeme?_eq_none s hb)))))))
    fun b _ => some (.blockComment b)

/-- The comment or preprocessing token at `s`, which starts `/` with `t` after it. -/
@[specialize] def slash? (header : Bool) (s t : ρ) (h : next? s = some ('/', t)) :
    Option (Element header s) :=
  (next? t).casesEq rfl (fun _ => ppTokenFrom? header s '/' t h) fun p h' => match p, h' with
    | (d, u), h' =>
      if hd : d = '*' then
        blockOrPartial header s u ((toList_of_next? h).trans (congrArg ('/' :: ·)
          ((toList_of_next? h').trans (congrArg (· :: toList u) hd))))
      else if d = '/' then (lineCommentCold s).map .lineComment
      else ppTokenFrom? header s '/' t h

/-- The comment or preprocessing token at `s`, recognizing header names if `header`: `none` at the
end, and before white space. -/
@[specialize] def element? (header : Bool) (s : ρ) : Option (Element header s) :=
  (next? s).casesEq rfl (fun _ => none) fun p h => match p, h with
    | (c, t), h =>
      if hc : c = '/' then
        slash? header s t (Eq.subst (motive := fun d => next? s = some (d, t)) hc h)
      else ppTokenFrom? header s c t h

/-- One step of phase 3 at `origin`. -/
structure Step (header : Bool) (origin : ρ) where
  /-- The white space before the next lexeme, as much as there is (maybe none). -/
  space : Lexeme WhiteSpaces origin
  /-- The next lexeme: `none` only at the end (`element_eq_none_iff`). -/
  element : Option (Element header space.after)

/-- Skip the white space at `s`, then read the comment or preprocessing token after it. -/
def step (header : Bool) (s : ρ) : Step header s :=
  let space := Lexer.whiteSpaces.lexemeOfEmpty nofun s
  ⟨space, element? header space.after⟩

/-- How phase 3 reads a stream type: the white space at a position, and the lexeme after it. The
white space is a `Lexeme`, so it is the one there is; the lexeme must be `element?`'s. By default
both come from the verified lexers (`Phase3.default`); a stream type may give its own, which
`@[csimp]` may refine to faster code. -/
class Phase3 (ρ : Type) [FiniteStream ρ Char] where
  space (s : ρ) : Lexeme WhiteSpaces s
  element? (header : Bool) (s : ρ) : Option (Element header s)
  element?_eq header s : element? header s = FiniteStream.element? header s

instance (priority := low) Phase3.default : Phase3 ρ where
  space s := Lexer.whiteSpaces.lexemeOfEmpty nofun s
  element? := FiniteStream.element?
  element?_eq _ _ := rfl

/-! ## What the fast path needs -/

section
variable {header : Bool} {s : ρ}

/-- **6.4p4**: elsewhere, the longest preprocessing token, or a loose literal where that token is a
quote of the last kind (**UB 6.4p3** `Behavior.quoteOther`). -/
theorem element?_eq_ppToken? {c w} (h : toList s = c :: w)
    (hn : c = '/' → w.head? ≠ some '*' ∧ w.head? ≠ some '/') :
    element? header s = ppToken? header s :=
  match next?_eq_some h with
  | ⟨t, ht, ht'⟩ =>
    if hc : c = '/' then match ho : next? t with
      | none => by
        simp [element?, slash?, Option.casesEq_some ht, Option.casesEq_none ho, hc, ppTokenFrom?_eq]
      | some (d, _) =>
        have hd : w.head? = some d := (congrArg List.head? ht'.symm).trans
          (congrArg List.head? (toList_of_next? ho))
        have hd₁ : d ≠ '*' := fun e => (hn hc).1 (hd.trans (congrArg some e))
        have hd₂ : d ≠ '/' := fun e => (hn hc).2 (hd.trans (congrArg some e))
        by simp [element?, slash?, Option.casesEq_some ht, Option.casesEq_some ho, hc, hd₁, hd₂,
          ppTokenFrom?_eq]
    else by simp [element?, Option.casesEq_some ht, hc, ppTokenFrom?_eq]

/-- A preprocessing token that is no quote of the last kind is what `ppToken?` reads. -/
private theorem ppToken?_of_lexeme (t : Lexeme (PreprocessingToken header) s)
    (h : (t.offset == 1 && quote? s) = false) : ppToken? header s = some (.ppToken t) :=
  match (Lexer.preprocessingToken header).lexeme?_longest s t.offset_le t.take_offset with
  | ⟨t', ht', _⟩ =>
    have ht' : Lexer.preprocessingToken.lexeme? header s = some t' :=
      (Lexer.preprocessingToken.lexeme?_eq header s).trans ht'
    by simp [ppToken?, ht', Subsingleton.elim t' t, h]

/-- Where a character that starts no comment and no quote begins a preprocessing token `t`, it is
the lexeme there. -/
theorem element?_of_ppToken (t : Lexeme (PreprocessingToken header) s) {c w}
    (h : toList s = c :: w) (hc : c ≠ '/' ∧ c ≠ '\'' ∧ c ≠ '"') :
    element? header s = some (.ppToken t) :=
  (element?_eq_ppToken? h (fun e => absurd e hc.1)).trans <| ppToken?_of_lexeme t <|
    match next?_eq_some h with | ⟨_, hu, _⟩ => by simp [quote?, hu, hc.2.1, hc.2.2]

/-- Where a character that starts no comment begins a preprocessing token `t` longer than one
character, it is the lexeme there: a quote and what follows are read loosely only when the token
is the quote alone. -/
theorem element?_of_ppToken_long (t : Lexeme (PreprocessingToken header) s) {c w}
    (h : toList s = c :: w) (hc : c ≠ '/') (hl : t.offset ≠ 1) :
    element? header s = some (.ppToken t) :=
  (element?_eq_ppToken? h (fun e => absurd e hc)).trans <| ppToken?_of_lexeme t (by simp [hl])

/-- At `//`, a line comment `t` is the lexeme there. -/
theorem element?_of_lineComment (t : Lexeme LineComment s) {w} (h : toList s = '/' :: '/' :: w) :
    element? header s = some (.lineComment t) :=
  match next?_eq_some h with
  | ⟨_, hu, hu'⟩ => match next?_eq_some hu', Lexer.lineComment.lexeme?_longest s t.offset_le
      t.take_offset with
    | ⟨_, hv, _⟩, ⟨t', ht', _⟩ => by
      simp [element?, slash?, Option.casesEq_some hu, Option.casesEq_some hv, lineCommentCold,
        Option.mem_def.mp ht', Subsingleton.elim t' t]

/-- At `/*`, a block comment `t` is the lexeme there. -/
theorem element?_of_blockComment (t : Lexeme BlockComment s) {w} (h : toList s = '/' :: '*' :: w) :
    element? header s = some (.blockComment t) :=
  match next?_eq_some h with
  | ⟨_, hu, hu'⟩ => match next?_eq_some hu', Lexer.blockComment.lexeme?_longest s t.offset_le
      t.take_offset with
    | ⟨_, hv, _⟩, ⟨t', ht', _⟩ => by
      simp [element?, slash?, blockOrPartial, Option.casesEq_some hu, Option.casesEq_some hv,
        Option.casesEq_some (Option.mem_def.mp ht'), Subsingleton.elim t' t]

end

end FiniteStream
