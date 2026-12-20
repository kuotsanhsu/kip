module

public import C17.Spec.Behavior
public import C17.Impl.CommentLexer
public import C17.Impl.PreprocessingTokenLexer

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
public
def LooseChar (p : Char → Prop) (w : List Char) : Prop :=
  Single p w ∨ ∃ c, c ≠ '\n' ∧ w = ['\\', c]

/-- The quote `q`, characters of `p` read loosely, then `q` again if it is there. -/
@[expose]
public
def Loose (q : Char) (p : Char → Prop) (w : List Char) : Prop :=
  ∃ s e, w = q :: (s ++ e) ∧ Star (LooseChar p) s ∧ (e = [q] ∨ e = [])

/-- **UB 6.4p3** `Behavior.quoteOther`: a `'` or `"` that is a preprocessing token of the last
kind, read with what follows it as Clang and GCC read a literal: up to the same quote, a backslash
taking the character after it, or else up to the end of the line. So `'\q'`
(`Behavior.invalidEscape`) and `''` are read whole, and `'abc` runs to the end of its line. -/
@[expose]
public
def LooseLiteral (w : List Char) : Prop := Loose '\'' CPlain w ∨ Loose '"' SPlain w

/-- Any character, to read to the end. -/
@[expose]
public
def AnyChar (_ : Char) : Prop := True

public
instance : DecidablePred AnyChar := fun _ => inferInstanceAs (Decidable True)
public
instance : CharClass AnyChar := ⟨CharSet.univ, fun c _ => CharSet.mem_univ c⟩

namespace FiniteStream.Lexer

namespace looseLiteral

/-- `\` and any character but new-line. -/
public
abbrev escape := (eq '\\').seq (sat NotNewLine)

public
theorem char_iff {p : Char → Prop} {w} : (Single p w ∨ escape.Lang w) ↔ LooseChar p w where
  mp h := match w, h with
    | _, .inl h => .inl h
    | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨c, hc, rfl⟩, rfl⟩ => .inr ⟨c, hc, rfl⟩
  mpr h := match w, h with
    | _, .inl h => .inl h
    | _, .inr ⟨c, hc, rfl⟩ => .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨c, hc, rfl⟩, rfl⟩

/-- `escape.runN`, named so that it specializes once per stream type for both quotes. -/
@[expose, specialize]
public
def escapeRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  escape.runN s n

/-- `Loose q p`, its characters read by `starOr`. -/
@[expose, inline]
public
def loose (q : Char) (p : Char → Prop) [DecidablePred p] [CharClass p]
    (hd : (sat p).first.Disjoint escape.first := by decide)
    (hff : ((sat p).orElse escape rfl hd).follow.Disjoint
      ((sat p).orElse escape rfl hd).first := by decide)
    (hq : (starOr p escape rfl (· == '\\') (hd := hd) (hff := hff)).follow.Disjoint
      (eq q |>.opt rfl).first := by decide) :
    Lexer (Loose q p) :=
  let body := (starOr p escape rfl (· == '\\') (hd := hd) (hff := hff)
    (gRun := escapeRunN)).subst fun _ => Star.congr char_iff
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
@[expose, inline]
public
def looseLiteral : Lexer LooseLiteral :=
  (looseLiteral.loose '\'' CPlain).orElse (looseLiteral.loose '"' SPlain)

/-- Everything to the end. -/
@[expose, inline]
public
def rest : Lexer fun w => ∀ c ∈ w, AnyChar c := star AnyChar

end FiniteStream.Lexer

namespace FiniteStream

variable {ρ : Type} [FiniteStream ρ Char]

/-! ## Lexemes -/

/-- What follows white space in phase 3. -/
public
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
public
inductive Kind where
  | blockComment | lineComment | partialComment | ppToken | looseLiteral
  deriving DecidableEq, Repr

variable {header : Bool} {origin : ρ}

@[expose, inline]
public
def kind : Element header origin → Kind
  | blockComment _ => .blockComment | lineComment _ => .lineComment
  | partialComment _ => .partialComment | ppToken _ => .ppToken | looseLiteral _ => .looseLiteral

/-- The kind as `--dump` prints it. -/
@[expose]
public
def Kind.name : Kind → String
  | .blockComment => "block" | .lineComment => "line" | .partialComment => "partial"
  | .ppToken => "pp-token" | .looseLiteral => "loose"

/-- Whether the lexeme is, or starts with, a preprocessing token. -/
@[expose]
public
def Kind.isPPToken : Kind → Bool | .ppToken | .looseLiteral => true | _ => false

/-- Just past the lexeme, at an offset from `origin` that is its length. -/
@[expose, inline]
public
def toPos : Element header origin → Pos origin
  | blockComment t | lineComment t | partialComment t | ppToken t | looseLiteral t => t.toPos

public
abbrev after (x : Element header origin) : ρ := x.toPos.after
public
abbrev length (x : Element header origin) : Nat := x.toPos.offset
public
abbrev text (x : Element header origin) : List Char := (toList origin).take x.length

public
theorem text_append : (x : Element header origin) → x.text ++ toList x.after = toList origin
  | blockComment t | lineComment t | partialComment t | ppToken t | looseLiteral t => t.text_append

/-- The characters of the lexeme, read from `origin` again. -/
@[expose, inline]
public
def read (x : Element header origin) : List Char := FiniteStream.read origin x.length

/-- Whether a header name has a character or comment start that makes it undefined: **UB 6.4.7p3**
`Behavior.headerNameCharacters`. -/
@[expose]
public
def headerNameUndefined (w : List Char) : Bool :=
  match w.head?, w.drop 1 |>.dropLast with
  | some '<', s => s.contains '\'' || s.contains '\\' || s.contains '"' || comment s
  | some '"', s => s.contains '\'' || s.contains '\\' || comment s
  | _, _ => false
where comment : List Char → Bool
  | a :: b :: rest => (a == '/' && (b == '/' || b == '*')) || comment (b :: rest)
  | _ => false

/-- Whether `w` is a header name that `headerNameUndefined` makes undefined. Kept a call: header
names are rare, and the scan loops that ask, one copy for each stream type, stay small without a
copy of the header-name lexer in each. -/
@[expose, noinline]
public
def headerNameCharacters (w : List Char) : Bool :=
  Lexer.headerName.accepts w && headerNameUndefined w

/-- The undefined behavior a lexeme shows by itself. Not `Behavior.nonBasicCharacter`, which
depends on phase 7, nor `Behavior.ucnInIdentifier`, which needs Annex D. -/
@[expose, inline]
public
def undefined (x : Element header origin) : List Behavior :=
  match x with
  | partialComment _ => [.partialComment]
  | looseLiteral _ => [.quoteOther]
  | ppToken _ =>
    if header && headerNameCharacters x.read then [.headerNameCharacters] else []
  | _ => []

end Element

/-- A partial comment, if `origin` is one: everything to the end. -/
@[expose, specialize]
public
def partialComment (origin : ρ) (h : PartialComment (toList origin)) :
    Lexeme PartialComment origin :=
  let t := Lexer.rest.lexemeOfEmpty nofun origin
  have e : toList t.after = [] :=
    List.suffix_nil.mp (t.longest.max_some (fun _ _ => trivial) (List.append_nil _).symm)
  ⟨t.toPos,
    Eq.subst (motive := fun r => MaxMunch PartialComment _ (some r)) e.symm (MaxMunch.whole h)⟩

/-- Whether `s` starts with a quote. -/
@[expose, inline]
public
def quote? (s : ρ) : Bool :=
  match next? s with
  | some (c, _) => c == '\'' || c == '"'
  | none => false

/-- The preprocessing token at `s`, but a quote of the last kind is read with what follows it as a
`LooseLiteral`: **UB 6.4p3** `Behavior.quoteOther`. (A token of one character that starts with a
quote is of the last kind: character constants and string literals take two at least.) -/
@[expose, specialize]
public
def ppToken? (header : Bool) (s : ρ) : Option (Element header s) :=
  match Lexer.preprocessingToken.lexeme? header s with
  | none => none
  | some t => some $
    if t.offset == 1 && quote? s then
      ((Lexer.looseLiteral.lexeme? s).map .looseLiteral).getD (.ppToken t)
    else .ppToken t

/-- `looseLiteral.lexeme?`, kept a call: loose literals are rare, and the loop that calls this stays
small without a copy of the lexer inside it. -/
@[expose, noinline, specialize]
public
def looseLiteralCold (s : ρ) : Option (Lexeme LooseLiteral s) :=
  Lexer.looseLiteral.lexeme? s
/-- `lineComment.lexeme?`, kept a call, for the same reason. -/
@[expose, noinline, specialize]
public
def lineCommentCold (s : ρ) : Option (Lexeme LineComment s) :=
  Lexer.lineComment.lexeme? s

/-- `ppToken?` for a caller that has read the first character, `c`, with `t` after it. -/
@[expose, specialize]
public
def ppTokenFrom? (header : Bool) (s : ρ) (c : Char) (t : ρ)
    (hnext : next? s = some (c, t)) : Option (Element header s) :=
  match Lexer.preprocessingToken.lexemeFrom? header s c t hnext with
  | none => none
  | some tok => some $
    if tok.offset == 1 && (c == '\'' || c == '"') then
      ((looseLiteralCold s).map .looseLiteral).getD (.ppToken tok)
    else .ppToken tok

theorem ppTokenFrom?_eq (header : Bool) (s : ρ) (c : Char) (t : ρ)
    (hnext : next? s = some (c, t)) : ppTokenFrom? header s c t hnext = ppToken? header s := by
  simp [ppTokenFrom?, ppToken?, looseLiteralCold, Lexer.preprocessingToken.lexemeFrom?_eq, quote?,
    hnext]

/-- What `/*` at `s` starts: a block comment, or else a partial comment. -/
@[expose, specialize]
public
def blockOrPartial (header : Bool) (s u : ρ)
    (e : toList s = '/' :: '*' :: toList u) : Option (Element header s) :=
  (Lexer.blockComment.lexeme? s).casesEq
    (fun hb => some (.partialComment (partialComment s (Eq.subst (motive := PartialComment) e.symm
      (PartialComment.of_none (Eq.subst (motive := fun l => MaxMunch BlockComment l none) e
        (Lexer.blockComment.lexeme?_eq_none hb)))))))
    fun b _ => some (.blockComment b)

/-- The comment or preprocessing token at `s`, which starts `/` with `t` after it. -/
@[expose, specialize]
public
def slash? (header : Bool) (s t : ρ) (h : next? s = some ('/', t)) :
    Option (Element header s) :=
  (next? t).casesEq (fun _ => ppTokenFrom? header s '/' t h) fun
    | (d, u), h' =>
      if hd : d = '*' then
        blockOrPartial header s u ((toList_of_next? h).trans (congrArg ('/' :: ·)
          ((toList_of_next? h').trans (congrArg (· :: toList u) hd))))
      else if d = '/' then (lineCommentCold s).map .lineComment
      else ppTokenFrom? header s '/' t h

/-- The comment or preprocessing token at `s`, recognizing header names if `header`: `none` at the
end, and before white space. -/
@[expose, specialize]
public
def element? (header : Bool) (s : ρ) : Option (Element header s) :=
  (next? s).casesEq (fun _ => none) fun
    | (c, t), h =>
      if hc : c = '/' then
        slash? header s t (Eq.subst (motive := fun d => next? s = some (d, t)) hc h)
      else ppTokenFrom? header s c t h

/-- One step of phase 3 at `origin`. -/
public
structure Step (header : Bool) (origin : ρ) where
  /-- The white space before the next lexeme, as much as there is (maybe none). -/
  space : Lexeme WhiteSpaces origin
  /-- The next lexeme: `none` only at the end (`element_eq_none_iff`). -/
  element : Option (Element header space.after)

/-- Skip the white space at `s`, then read the comment or preprocessing token after it. -/
@[expose]
public
def step (header : Bool) (s : ρ) : Step header s :=
  let space := Lexer.whiteSpaces.lexemeOfEmpty nofun s
  ⟨space, element? header space.after⟩

/-- How phase 3 reads a stream type: the white space at a position, and the lexeme after it. The
white space is a `Lexeme`, so it is the one there is; the lexeme must be `element?`'s. By default
both come from the verified lexers (`Phase3.default`); a stream type may give its own, which
`@[csimp]` may refine to faster code. -/
public
class Phase3 (ρ : Type) [FiniteStream ρ Char] where
  space (s : ρ) : Lexeme WhiteSpaces s
  element? (header : Bool) (s : ρ) : Option (Element header s)
  element?_eq header s : element? header s = FiniteStream.element? header s

public
instance (priority := low) Phase3.default : Phase3 ρ where
  space s := Lexer.whiteSpaces.lexemeOfEmpty nofun s
  element? := FiniteStream.element?
  element?_eq _ _ := rfl

/-! ## What the fast path needs -/

section
variable {header : Bool} {s : ρ}

/-- **6.4p4**: elsewhere, the longest preprocessing token, or a loose literal where that token is a
quote of the last kind (**UB 6.4p3** `Behavior.quoteOther`). -/
public
theorem element?_eq_ppToken? {c w} (h : toList s = c :: w)
    (hn : c = '/' → w.head? ≠ some '*' ∧ w.head? ≠ some '/') :
    element? header s = ppToken? header s :=
  match next?_eq_some h with
  | ⟨t, ht, ht'⟩ =>
    if hc : c = '/' then match ho : next? t with
      | none =>
        calc element? header s
         _ = if _ : c = '/' then _ else _ := Option.casesEq_some ht
         _ = slash? header s t _ := dite_eq_left hc
         _ = ppTokenFrom? header s '/' t _ := Option.casesEq_none ho
         _ = ppToken? header s := ppTokenFrom?_eq ..
      | some (d, _) =>
        have hd : w.head? = some d := (congrArg List.head? ht'.symm).trans
          (congrArg List.head? (toList_of_next? ho))
        have hd₁ : d ≠ '*' := (hn hc).1 ∘ hd.trans ∘ congrArg some
        have hd₂ : d ≠ '/' := (hn hc).2 ∘ hd.trans ∘ congrArg some
        calc element? header s
         _ = if _ : c = '/' then _ else _ := Option.casesEq_some ht
         _ = slash? header s t _ := dite_eq_left hc
         _ = if _ : d = '*' then _ else _ := Option.casesEq_some ho
         _ = if d = '/' then _ else _ := dite_eq_right hd₁
         _ = ppTokenFrom? header s '/' t _ := ite_eq_right hd₂
         _ = ppToken? header s := ppTokenFrom?_eq ..
    else
      calc element? header s
       _ = if _ : c = '/' then _ else _ := Option.casesEq_some ht
       _ = ppTokenFrom? header s c t ht := dite_eq_right hc
       _ = ppToken? header s := ppTokenFrom?_eq ..

/-- A preprocessing token that is no quote of the last kind is what `ppToken?` reads. -/
theorem ppToken?_of_lexeme (t : Lexeme (PreprocessingToken header) s)
    (h : (t.offset == 1 && quote? s) = false) : ppToken? header s = some (.ppToken t) :=
  match (Lexer.preprocessingToken header).lexeme?_longest t.offset_le t.take_offset with
  | ⟨t', ht', _⟩ =>
    have ht' : Lexer.preprocessingToken.lexeme? header s = some t' :=
      (Lexer.preprocessingToken.lexeme?_eq header s).trans ht'
    by simp [ppToken?, ht', Subsingleton.elim t' t, h]

/-- Where a character that starts no comment and no quote begins a preprocessing token `t`, it is
the lexeme there. -/
public
theorem element?_of_ppToken (t : Lexeme (PreprocessingToken header) s) {c w}
    (h : toList s = c :: w) (hc : c ≠ '/' ∧ c ≠ '\'' ∧ c ≠ '"') :
    element? header s = some (.ppToken t) :=
  (element?_eq_ppToken? h (fun e => absurd e hc.1)).trans $ ppToken?_of_lexeme t $
    match next?_eq_some h with | ⟨_, hu, _⟩ => by simp [quote?, hu, hc.2.1, hc.2.2]

/-- Where a character that starts no comment begins a preprocessing token `t` longer than one
character, it is the lexeme there: a quote and what follows are read loosely only when the token
is the quote alone. -/
public
theorem element?_of_ppToken_long (t : Lexeme (PreprocessingToken header) s) {c w}
    (h : toList s = c :: w) (hc : c ≠ '/') (hl : t.offset ≠ 1) :
    element? header s = some (.ppToken t) :=
  (element?_eq_ppToken? h (fun e => absurd e hc)).trans $ ppToken?_of_lexeme t (by simp [hl])

/-- At `//`, a line comment `t` is the lexeme there. -/
public
theorem element?_of_lineComment (t : Lexeme LineComment s) {w} (h : toList s = '/' :: '/' :: w) :
    element? header s = some (.lineComment t) :=
  match next?_eq_some h with
  | ⟨_, hu, hu'⟩ => match next?_eq_some hu', Lexer.lineComment.lexeme?_longest t.offset_le
      t.take_offset with
    | ⟨_, hv, _⟩, ⟨t', ht', _⟩ =>
      calc element? header s
       _ = if _ : '/' = '/' then _ else _ := Option.casesEq_some hu
       _ = slash? header s _ hu := dite_eq_left rfl
       _ = if _ : '/' = '*' then _ else _ := Option.casesEq_some hv
       _ = if '/' = '/' then _ else _ := dite_eq_right (by decide)
       _ = (lineCommentCold s).map .lineComment := ite_eq_left rfl
       _ = some (.lineComment t') := congrArg _ (Option.mem_def.mp ht')
       _ = some (.lineComment t) := Subsingleton.elim t' t ▸ rfl

/-- At `/*`, a block comment `t` is the lexeme there. -/
public
theorem element?_of_blockComment (t : Lexeme BlockComment s) {w} (h : toList s = '/' :: '*' :: w) :
    element? header s = some (.blockComment t) :=
  match next?_eq_some h with
  | ⟨_, hu, hu'⟩ => match next?_eq_some hu', Lexer.blockComment.lexeme?_longest t.offset_le
      t.take_offset with
    | ⟨_, hv, _⟩, ⟨t', ht', _⟩ =>
      calc element? header s
       _ = if _ : '/' = '/' then _ else _ := Option.casesEq_some hu
       _ = slash? header s _ hu := dite_eq_left rfl
       _ = if _ : '*' = '*' then _ else _ := Option.casesEq_some hv
       _ = blockOrPartial header s _ _ := dite_eq_left rfl
       _ = some (.blockComment t') := Option.casesEq_some (Option.mem_def.mp ht')
       _ = some (.blockComment t) := Subsingleton.elim t' t ▸ rfl

/-- At `/*` with no closing `*/`, a partial comment is the lexeme there. -/
public
theorem element?_of_partialComment {w} (h : toList s = '/' :: '*' :: w)
    (hb : Lexer.blockComment.lexeme? s = none) :
    (element? header s).map Element.kind = some .partialComment :=
  match next?_eq_some h with
  | ⟨_, hu, hu'⟩ => match next?_eq_some hu' with
    | ⟨_, hv, _⟩ =>
      have :=
        calc element? header s
         _ = if _ : '/' = '/' then _ else _ := Option.casesEq_some hu
         _ = slash? header s _ hu := dite_eq_left rfl
         _ = if _ : '*' = '*' then _ else _ := Option.casesEq_some hv
         _ = blockOrPartial header s _ _ := dite_eq_left rfl
         _ = some (.partialComment _) := Option.casesEq_none hb
      congrArg (Option.map Element.kind) this

end

end FiniteStream
