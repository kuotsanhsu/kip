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
* **UB 6.4p3** `Behavior.quoteOther`: a `'` or `"` that is a preprocessing token of the last kind is read with
  what follows it as a `LooseLiteral`, as Clang and GCC read literals. Read as a one-character
  token, a line of unmatched quotes such as `'\'\'\'…` made every quote scan the rest of the line
  again, which took time quadratic in the length of the line. -/

open FiniteStream Lexer Comment

variable {ρ : Type} [FiniteStream ρ Char]

/-! ## Literals read loosely -/

/-- A character of a literal read loosely: one of `p`, or `\` and any character but new-line. -/
def LooseChar (p : Char → Prop) (w : List Char) : Prop :=
  Single p w ∨ ∃ c, c ≠ '\n' ∧ w = ['\\', c]

/-- The quote `q`, characters of `p` read loosely, then `q` again if it is there. -/
def Loose (q : Char) (p : Char → Prop) (w : List Char) : Prop :=
  ∃ s e, w = q :: (s ++ e) ∧ Star (LooseChar p) s ∧ (e = [q] ∨ e = [])

/-- **UB 6.4p3** `Behavior.quoteOther`: a `'` or `"` that is a preprocessing token of the last kind, read with
what follows it as Clang and GCC read a literal: up to the same quote, a backslash taking the
character after it, or else up to the end of the line. So `'\q'` (`Behavior.invalidEscape`) and
`''` are read whole, and `'abc` runs to the end of its line. -/
def LooseLiteral (w : List Char) : Prop := Loose '\'' CPlain w ∨ Loose '"' SPlain w

@[inline] def looseChar (p : Char → Prop) [DecidablePred p] [CharClass p]
    (hd : (sat p).first.Disjoint ((eq '\\').seq (sat NotNewLine)).first := by decide) :
    Lexer (LooseChar p) :=
  ((sat p).orElse ((eq '\\').seq (sat NotNewLine)) rfl hd).subst fun w => {
    mp h := match w, h with
      | _, .inl h => .inl h
      | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨c, hc, rfl⟩, rfl⟩ => .inr ⟨c, hc, rfl⟩
    mpr h := match w, h with
      | _, .inl h => .inl h
      | _, .inr ⟨c, hc, rfl⟩ => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨c, hc, rfl⟩, rfl⟩ }

@[inline] def loose (q : Char) (p : Char → Prop) [DecidablePred p] [CharClass p]
    (hd : (sat p).first.Disjoint ((eq '\\').seq (sat NotNewLine)).first := by decide)
    (hq : (many (looseChar p hd) rfl rfl).follow.Disjoint (eq q |>.opt rfl).first := by decide) :
    Lexer (Loose q p) :=
  ((eq q).seq ((many (looseChar p hd) rfl rfl).seq ((eq q).opt rfl) hq) rfl).subst fun w => {
    mp h := match w, h with
      | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inl ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ => ⟨s, _, rfl, hs, .inl rfl⟩
      | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inr rfl, rfl⟩, rfl⟩ => ⟨s, _, rfl, hs, .inr rfl⟩
    mpr h := match w, h with
      | _, ⟨s, _, rfl, hs, .inl rfl⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inl ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
      | _, ⟨s, _, rfl, hs, .inr rfl⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, _, hs, .inr rfl, rfl⟩, rfl⟩ }

@[inline] def looseLiteral : Lexer LooseLiteral := (loose '\'' CPlain).orElse (loose '"' SPlain)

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

inductive Kind where
  | blockComment | lineComment | partialComment | ppToken | looseLiteral
  deriving DecidableEq, Repr

variable {header : Bool} {origin : ρ}

@[inline] def kind : Element header origin → Kind
  | blockComment _ => .blockComment
  | lineComment _ => .lineComment
  | partialComment _ => .partialComment
  | ppToken _ => .ppToken
  | looseLiteral _ => .looseLiteral

/-- The kind as `--dump` prints it. -/
def Kind.name : Kind → String
  | .blockComment => "block" | .lineComment => "line" | .partialComment => "partial"
  | .ppToken => "pp-token" | .looseLiteral => "loose"

/-- Whether the lexeme is, or starts with, a preprocessing token. -/
def Kind.isPPToken : Kind → Bool
  | .ppToken | .looseLiteral => true
  | _ => false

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
where comment (s : List Char) : Bool := (s.zip s.tail).any fun (a, b) => a == '/' && (b == '/' || b == '*')

/-- The undefined behavior a lexeme shows by itself. Not `Behavior.nonBasicCharacter`, which
depends on phase 7, nor `Behavior.ucnInIdentifier`, which needs Annex D. -/
@[inline] def undefined (x : Element header origin) : List Behavior :=
  match x with
  | partialComment _ => [.partialComment]
  | looseLiteral _ => [.quoteOther]
  | ppToken _ =>
    let w := x.read
    if header && PreprocessingToken.headerName.accepts w && headerNameUndefined w
    then [.headerNameCharacters] else []
  | _ => []

end Element

/-- A partial comment, if `origin` is one: everything to the end. -/
def partialComment (origin : ρ) (h : PartialComment (toList origin)) :
    Lexeme PartialComment origin :=
  let t := rest.lexemeOfEmpty nofun origin
  have e : toList t.after = [] :=
    List.suffix_nil.mp (t.longest.max_some (fun _ _ => trivial) (List.append_nil _).symm)
  ⟨t.toPos, e ▸ MaxMunch.whole h⟩

/-- Whether `s` starts with a quote. -/
@[inline] def quote? (s : ρ) : Bool :=
  match next? s with
  | some (c, _) => c == '\'' || c == '"'
  | none => false

/-- The preprocessing token at `s`, but a quote of the last kind is read with what follows it as a
`LooseLiteral`: **UB 6.4p3** `Behavior.quoteOther`. (A token of one character that starts with a
quote is of the last kind: character constants and string literals take two at least.) -/
@[inline] def ppToken? (header : Bool) (s : ρ) : Option (Element header s) :=
  match PreprocessingToken.lexeme? header s with
  | none => none
  | some t => some <|
    if t.offset == 1 && quote? s then ((looseLiteral.lexeme? s).map .looseLiteral).getD (.ppToken t)
    else .ppToken t

/-- The comment or preprocessing token at `s`, recognizing header names if `header`: `none` at the
end, and before white space. -/
@[inline] def element? (header : Bool) (s : ρ) : Option (Element header s) :=
  match h : next? s with
  | some ('/', t) => match h' : next? t with
    | some ('*', u) => match hb : blockComment.lexeme? s with
      | some b => some (.blockComment b)
      | none => some (.partialComment (partialComment s (by
          have e : toList s = '/' :: '*' :: toList u := by
            rw [toList_eq s, h]; show '/' :: toList t = _; rw [toList_eq t, h']
          exact e ▸ partial_of_none (e ▸ blockComment.lexeme?_eq_none s hb))))
    | some ('/', _) => (lineComment.lexeme? s).map .lineComment
    | _ => ppToken? header s
  | _ => ppToken? header s

/-- One step of phase 3 at `origin`. -/
structure Step (header : Bool) (origin : ρ) where
  /-- The white space before the next lexeme, as much as there is (maybe none). -/
  space : Lexeme WhiteSpaces origin
  /-- The next lexeme: `none` only at the end (`element_eq_none_iff`). -/
  element : Option (Element header space.after)

/-- Skip the white space at `s`, then read the comment or preprocessing token after it. -/
@[inline] def step (header : Bool) (s : ρ) : Step header s :=
  let space := whiteSpaces.lexemeOfEmpty nofun s
  ⟨space, element? header space.after⟩

/-- How phase 3 reads a stream type: the white space at a position, and the lexeme after it. The
white space is a `Lexeme`, so it is the one there is; the lexeme must be `element?`'s. By default
both come from the verified lexers (`Phase3.default`); a stream type may give its own, which
`@[csimp]` may refine to faster code. -/
class Phase3 (ρ : Type) [FiniteStream ρ Char] where
  space (s : ρ) : Lexeme WhiteSpaces s
  element? (header : Bool) (s : ρ) : Option (Element header s)
  element?_eq header s : element? header s = _root_.element? header s

instance (priority := low) Phase3.default : Phase3 ρ where
  space s := whiteSpaces.lexemeOfEmpty nofun s
  element? := _root_.element?
  element?_eq _ _ := rfl

/-! ## What the fast path needs -/

section
variable {header : Bool} {s : ρ}

theorem PreprocessingToken.not_nil : ¬PreprocessingToken header [] := by
  cases header
  · exact (PreprocessingToken.lex false).not_nil rfl
  · exact (PreprocessingToken.lex true).not_nil rfl

/-- **6.4p4**: elsewhere, the longest preprocessing token, or a loose literal where that token is a
quote of the last kind (**UB 6.4p3** `Behavior.quoteOther`). -/
theorem element?_eq_ppToken? {c w} (h : toList s = c :: w)
    (hn : c = '/' → w.head? ≠ some '*' ∧ w.head? ≠ some '/') :
    element? header s = ppToken? header s := by
  obtain ⟨t, ht, ht'⟩ := next?_eq_some h
  unfold element?
  split
  next t₁ h₁ =>
    rw [ht] at h₁; cases h₁
    split
    next u₁ h₂ =>
      have : w = '*' :: toList u₁ := by rw [← ht', toList_eq t, h₂]
      simp [this] at hn
    next u₁ h₂ =>
      have : w = '/' :: toList u₁ := by rw [← ht', toList_eq t, h₂]
      simp [this] at hn
    next => rfl
  next => rfl

/-- Where a character that starts no comment and no quote begins a preprocessing token `t`, it is
the lexeme there. -/
theorem element?_of_ppToken (t : Lexeme (PreprocessingToken header) s) {c w} (h : toList s = c :: w)
    (hc : c ≠ '/' ∧ c ≠ '\'' ∧ c ≠ '"') : element? header s = some (.ppToken t) := by
  rw [element?_eq_ppToken? h (fun e => absurd e hc.1)]
  have hq : quote? s = false := by
    obtain ⟨u, hu, -⟩ := next?_eq_some h
    simp [quote?, hu, hc.2.1, hc.2.2]
  obtain ⟨t', ht', -⟩ := (PreprocessingToken.lex header).lexeme?_longest s t.offset_le t.take_offset
  rw [← PreprocessingToken.lexeme?_eq] at ht'
  unfold ppToken?
  rw [Option.mem_def.mp ht', Subsingleton.elim t' t]
  simp [hq]

/-- Where a character that starts no comment begins a preprocessing token `t` longer than one
character, it is the lexeme there: a quote and what follows are read loosely only when the token
is the quote alone. -/
theorem element?_of_ppToken_long (t : Lexeme (PreprocessingToken header) s) {c w}
    (h : toList s = c :: w) (hc : c ≠ '/') (hl : t.offset ≠ 1) :
    element? header s = some (.ppToken t) := by
  rw [element?_eq_ppToken? h (fun e => absurd e hc)]
  obtain ⟨t', ht', -⟩ := (PreprocessingToken.lex header).lexeme?_longest s t.offset_le t.take_offset
  rw [← PreprocessingToken.lexeme?_eq] at ht'
  unfold ppToken?
  rw [Option.mem_def.mp ht', Subsingleton.elim t' t]
  simp [hl]

end
