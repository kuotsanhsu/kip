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
instance : CharClass AnyChar := .any _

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
@[specialize]
def escapeRunN {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    Option (ρ × Nat) :=
  escape.runN s n

/-- `Loose q p`, its characters read by `starOr`. -/
@[inline]
def loose (q : Char) (p : Char → Prop) [DecidablePred p] [CharClass p]
    (hd : (sat p).first.Disjoint escape.first := by decide)
    (hff : ((sat p).orElse escape rfl hd).follow.Disjoint
      ((sat p).orElse escape rfl hd).first := by decide)
    (hq : (starOr p escape rfl (· == '\\') (hd := hd) (hff := hff)).follow.Disjoint
      (eqAgain q |>.opt rfl).first := by decide) :
    Lexer (Loose q p) :=
  let body := (starOr p escape rfl (· == '\\') (hd := hd) (hff := hff)
    (gRun := escapeRunN)).subst fun _ => Star.congr char_iff
  ((eq q).seq (body.seq ((eqAgain q).opt rfl) hq) rfl).subst fun w =>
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
@[inline]
public
def looseLiteral : Lexer LooseLiteral :=
  (looseLiteral.loose '\'' CPlain).orElse (looseLiteral.loose '"' SPlain)
public
theorem looseLiteral.lang_not_nil : ¬LooseLiteral [] := looseLiteral.not_nil rfl

/-- Everything to the end. -/
@[inline]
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

variable {header : Bool} {origin : ρ}

@[expose, inline]
public
def kind : Element header origin → Kind
  | blockComment _ => .blockComment | lineComment _ => .lineComment
  | partialComment _ => .partialComment | ppToken _ => .ppToken | looseLiteral _ => .looseLiteral

/-- The kind as `--dump` prints it. -/
public
def Kind.name : Kind → String
  | .blockComment => "block" | .lineComment => "line" | .partialComment => "partial"
  | .ppToken => "pp-token" | .looseLiteral => "loose"

/-- Whether the lexeme is, or starts with, a preprocessing token. -/
@[inline]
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
@[inline]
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
@[noinline]
def headerNameCharacters (w : List Char) : Bool :=
  Lexer.headerName.accepts w && headerNameUndefined w

/-- The undefined behavior a lexeme of `kind` and `n` characters shows by itself. Not
`Behavior.nonBasicCharacter`, which depends on phase 7, nor `Behavior.ucnInIdentifier`, which needs
Annex D. -/
@[inline]
public
def Kind.undefined (kind : Kind) (header : Bool) (origin : ρ) (n : Nat) : List Behavior :=
  match kind with
  | partialComment => [.partialComment]
  | looseLiteral => [.quoteOther]
  | ppToken => if header && headerNameCharacters (FiniteStream.read origin n) then [.headerNameCharacters] else []
  | _ => []

@[inline]
public
def undefined (x : Element header origin) : List Behavior := x.kind.undefined header origin x.length

/-- `x?` is an element of `kind` that ends at `after`, `n` characters on. -/
public
inductive Found : Option (Element header origin) → Kind → ρ → Nat → Prop where
  | mk (x : Element header origin) : Found (some x) x.kind x.after x.length

/-- `x?`, taken apart: `stop` if it is `none`, or else `found` of its kind, its end and its length. -/
@[expose, inline]
public
def elim {α : Type} : (x? : Option (Element header origin)) → (stop : x? = none → α) →
    (found : (kind : Kind) → (after : ρ) → (n : Nat) → Found x? kind after n → α) → α
  | none, stop, _ => stop rfl
  | some x, _, found => found x.kind x.after x.length (.mk x)

variable {α : Type} {x? : Option (Element header origin)} {stop : x? = none → α}
  {found : (kind : Kind) → (after : ρ) → (n : Nat) → Found x? kind after n → α}

public
theorem elim_none : ∀ h, stop h = elim x? stop found := fun h => by subst h; rfl

public
theorem elim_found {kind after n} : ∀ h, found kind after n h = elim x? stop found := fun h => by cases h; rfl

public
theorem elim_congr {y? : Option (Element header origin)} (h : x? = y?) (stop : y? = none → α) found :
    elim x? (fun e => stop (h ▸ e)) (fun kind after n e => found kind after n (h ▸ e)) = elim y? stop found :=
  by subst h; rfl

end Element

/-- A partial comment, if `origin` is one: everything to the end. -/
@[specialize]
def partialComment (origin : ρ) (h : PartialComment (toList origin)) :
    Lexeme PartialComment origin :=
  let t := Lexer.rest.lexemeOfEmpty nofun origin
  have e : toList t.after = [] :=
    List.suffix_nil.mp (t.longest.max_some (fun _ _ => trivial) (List.append_nil _).symm)
  ⟨t.toPos, e ▸ .whole h⟩

/-- Whether `s` starts with a quote. -/
@[inline]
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
@[noinline, specialize]
def looseLiteralCold (s : ρ) : Option (Lexeme LooseLiteral s) :=
  Lexer.looseLiteral.lexeme? s
/-- `lineComment.lexeme?`, kept a call, for the same reason. -/
@[noinline, specialize]
def lineCommentCold (s : ρ) : Option (Lexeme LineComment s) :=
  Lexer.lineComment.lexeme? s

/-- `ppToken?` for a caller that has read the first character, `c`, with `t` after it. -/
@[specialize]
public
def ppTokenFrom? (header : Bool) (s : ρ) (c : Char) (t : ρ)
    (hnext : next? s = some (c, t)) : Option (Element header s) :=
  match Lexer.preprocessingToken.lexemeFrom? header s c t hnext with
  | none => none
  | some tok => some $
    if tok.offset == 1 && (c == '\'' || c == '"') then
      ((looseLiteralCold s).map .looseLiteral).getD (.ppToken tok)
    else .ppToken tok

/-- What `/*` at `s` starts: a block comment, or else a partial comment. -/
@[specialize]
def blockOrPartial (header : Bool) (s u : ρ)
    (e : toList s = '/' :: '*' :: toList u) : Option (Element header s) :=
  (Lexer.blockComment.lexeme? s).casesEq
    (fun hb => some $ .partialComment $ partialComment s $
      e ▸ PartialComment.of_none (e ▸ Lexer.blockComment.lexeme?_eq_none hb))
    (fun b _ => some $ .blockComment b)

/-- The comment or preprocessing token at `s`, which starts `/` with `t` after it. -/
@[specialize]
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
        slash? header s t (hc ▸ h)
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

/-- How phase 3 reads a stream type. The scan loops say what to do with what is read (`k`; `stop` and
`found`), and get it as separate arguments, each with its proof, not as a `Lexeme` or an `Element`:
the compiler makes the loops' code out of these functions, and passes the arguments in registers, so
that nothing is allocated. The proofs say what is read: the white space there is, and `element?`'s
lexeme. By default both come from the verified lexers (`Phase3.default`). -/
public
class Phase3 (ρ : Type) [FiniteStream ρ Char] where
  space {α : Type} (s : ρ) (k : (after : ρ) → (n : Nat) → IsLexeme WhiteSpaces s after n → α) : α
  space_eq {α : Type} {s : ρ} (k : (after : ρ) → (n : Nat) → IsLexeme WhiteSpaces s after n → α)
    (t : Lexeme WhiteSpaces s) : space s k = k t.after t.offset (.mk t)
  element {α : Type} (header : Bool) (s : ρ) (stop : element? header s = none → α)
    (found : (kind : Element.Kind) → (after : ρ) → (n : Nat) → Element.Found (element? header s) kind after n → α) : α
  element_eq {α : Type} (header : Bool) (s : ρ) (stop : _ → α) found :
    element header s stop found = Element.elim (element? header s) stop found

/-- The phase 3 of any code for the white space and for `element?`. -/
@[inline, expose, instance_reducible]
public
def Phase3.of (space : (s : ρ) → Lexeme WhiteSpaces s) (elem? : (header : Bool) → (s : ρ) → Option (Element header s))
    (h : ∀ header s, elem? header s = element? header s) : Phase3 ρ where
  space s k := let t := space s; k t.after t.offset (.mk t)
  space_eq {_ s} _ t := Subsingleton.elim (space s) t ▸ rfl
  element header s stop found := Element.elim (elem? header s) (fun e => stop (h header s ▸ e)) fun kind after n e =>
    found kind after n (h header s ▸ e)
  element_eq header s := Element.elim_congr (h header s)

public
instance (priority := low) Phase3.default : Phase3 ρ :=
  .of (Lexer.whiteSpaces.lexemeOfEmpty nofun) element? fun _ _ => rfl

end FiniteStream
