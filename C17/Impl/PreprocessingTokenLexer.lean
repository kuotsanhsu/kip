module

public import C17.Impl.IdentNumberLexer
public import C17.Impl.LiteralLexer

/-! # Lexing preprocessing tokens (6.4)

The lexers of each kind, put together. Header names meet the rest by longest match. The rest are
told apart by their first character (`preprocessingToken.step`), which is proved to lex as the
longest match of them all (`preprocessingToken.nonOtherRunN_eq`); a character that starts none of
them is a token of the last kind. -/

/-! ## Each non-white-space character that cannot be one of the above (6.4) -/

theorem mem_filterMap_singleton {c : Char} {ws : List (List Char)} :
    [c] ∈ ws ↔ c ∈ ws.filterMap fun | [d] => some d | _ => none where
  mp h := List.mem_filterMap.mpr ⟨[c], h, rfl⟩
  mpr h := match List.mem_filterMap.mp h with
    | ⟨[_], hw, e⟩ => Eq.subst (motive := ([·] ∈ ws)) (Option.some.inj e) hw

public
theorem Punctuator.singleton_iff {c} : Punctuator [c] ↔ c ∈ singlePunctuators :=
  mem_filterMap_singleton.trans (iff_of_eq (congrArg (c ∈ ·) (by decide +kernel)))

public
theorem Identifier.singleton_iff {c} : Identifier [c] ↔ Nondigit c where
  mp h := match iff_concat.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => Eq.subst (motive := Nondigit) (List.cons.inj e).1.symm hd
    | ⟨_, _, .inr (.u ..), _, e⟩ | ⟨_, _, .inr (.U ..), _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .nondigit [c] (.inl ⟨c, h, rfl⟩)

public
theorem PPNumber.singleton_iff {c} : PPNumber [c] ↔ Digit c where
  mp h := match FiniteStream.Lexer.ppNumber.iff_concat.mp h with
    | ⟨_, _, .inl ⟨_, hd, rfl⟩, _, e⟩ => Eq.subst (motive := Digit) (List.cons.inj e).1.symm hd
    | ⟨_, _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, rfl⟩, rfl⟩, _, e⟩ => nomatch (List.cons.inj e).2
  mpr h := .digit c h

theorem HeaderName.not_singleton {c} : ¬HeaderName [c] := (go · rfl)
where go {w} : HeaderName w → w ≠ [c]
  | .angle s _, e | .quote s _, e =>
    List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil _ _) (List.cons.inj e).2

/-- Two characters around a middle are no one character. -/
theorem append_cons_append_ne_singleton {p q : List Char} {a b c : Char} :
    p ++ a :: (q ++ [b]) ≠ [c] :=
  match p with
  | [] | _ :: _ => fun e => nomatch (List.append_eq_nil_iff.mp (List.cons.inj e).2).2

theorem CharacterConstant.not_singleton {c} : ¬CharacterConstant [c] := (go · rfl)
where go {w} : CharacterConstant w → w ≠ [c] | .mk .. => append_cons_append_ne_singleton

theorem StringLiteral.not_singleton {c} : ¬StringLiteral [c] := (go · rfl)
where go {w} : StringLiteral w → w ≠ [c] | .mk .. => append_cons_append_ne_singleton

/-- The characters of the last kind of preprocessing token are those of `OtherChar`. -/
public
theorem OtherChar.iff {c} : OtherChar c ↔ ¬WhiteSpace c ∧ ¬HeaderName [c] ∧ ¬Identifier [c] ∧
    ¬PPNumber [c] ∧ ¬CharacterConstant [c] ∧ ¬StringLiteral [c] ∧ ¬Punctuator [c] where
  mp
    | ⟨hw, hn, hd, hp⟩ => ⟨hw, HeaderName.not_singleton, hn ∘ Identifier.singleton_iff.mp,
      hd ∘ PPNumber.singleton_iff.mp, CharacterConstant.not_singleton,
      StringLiteral.not_singleton, hp ∘ Punctuator.singleton_iff.mp⟩
  mpr
    | ⟨hw, _, hi, hn, _, _, hp⟩ => ⟨hw, hi ∘ Identifier.singleton_iff.mpr,
      hn ∘ PPNumber.singleton_iff.mpr, hp ∘ Punctuator.singleton_iff.mpr⟩

/-! ## Preprocessing tokens (6.4) -/

namespace FiniteStream.Lexer.preprocessingToken

/-- Every kind but header names and the last. Identifiers, character constants and string literals
can start alike, as can pp-numbers and punctuators; no two kinds from different groups can. -/
public
abbrev NonOther (w : List Char) : Prop :=
  (Identifier w ∨ CharacterConstant w ∨ StringLiteral w) ∨ (PPNumber w ∨ Punctuator w)

/-- `NonOther` by longest match: the specification of `nonOtherRunN`. -/
@[inline]
public
abbrev nonOtherSpec : Lexer NonOther :=
  longest (longest identifier (longest characterConstant stringLiteral))
    (longest ppNumber punctuator)

/-! ### First-character dispatch

Each lexer's `runN` gets a name of its own, so that it specializes to the stream type once. -/

variable {ρ : Type} [FiniteStream ρ Char]

/-- The rest of an identifier from `t`, after its first character. -/
@[specialize]
def identifierTail (t : ρ) (n : Nat) : ρ × Nat :=
  scanSatOr identifier.Ascii (· == '\\') (universalCharacterNameRunN · ·)
    ⟨_, rfl, fun _ _ => rfl⟩ t n
/-- The rest of a pp-number from `t`, after its first digit. -/
@[specialize]
def ppNumberTail (t : ρ) (n : Nat) : ρ × Nat :=
  scanSatOr ppNumber.Plain ppNumber.isExtra (ppNumber.extraRunN · ·) ⟨_, rfl, fun _ _ => rfl⟩ t n
@[specialize]
def identifierRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := identifier.runN s n
@[specialize]
def characterConstantRunN (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  characterConstant.runN s n
@[specialize]
def stringLiteralRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := stringLiteral.runN s n
@[specialize]
def ppNumberRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := ppNumber.runN s n
@[specialize]
def punctuatorRunN (s : ρ) (n : Nat) : Option (ρ × Nat) := punctuator.runN s n

/-- `nonOtherSpec` at `s`, where the first character `c`, with `t` after it, decides which lexers
can match: after `u`, `U` and `L`, an identifier, a character constant or a string literal; after
another nondigit, an identifier; after `\`, an identifier that starts with a universal character
name; after a digit, a pp-number; after `.`, a pp-number or a punctuator; after `"`, a string
literal; after `'`, a character constant; after any other character, at most a punctuator, looked
up in the trie from `c`. Identifiers and pp-numbers past their first character run on from `t`,
without reading `c` again. -/
@[specialize]
public
def step (s : ρ) (c : Char) (t : ρ) (n : Nat) : Option (ρ × Nat) :=
  if c = 'u' ∨ c = 'U' ∨ c = 'L' then
    pickLonger (identifierTail t (n + 1)) $ pickLonger (characterConstantRunN s n) (stringLiteralRunN s n)
  else if Nondigit c then identifierTail t (n + 1)
  else if c = '\\' then identifierRunN s n
  else if Digit c then ppNumberTail t (n + 1)
  else if c = '.' then pickLonger (ppNumberRunN s n) (punctuatorRunN s n)
  else if c = '"' then stringLiteralRunN s n
  else if c = '\'' then characterConstantRunN s n
  else punctuator.trie.next c >>= Trie.runN t (n + 1)

/-- `step` at the first character of `s`. -/
@[specialize]
public
def nonOtherRunN (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  next? s >>= fun (c, t) => step s c t n

/-- After a nondigit, an identifier is the run of its rest. -/
theorem identifier_runN {s t : ρ} {c : Char} {n : Nat} (hnext : next? s = some (c, t))
    (hc : Nondigit c) : some (identifierTail t (n + 1)) = identifier.runN s n :=
  show _ = ((sat Nondigit).runN s n <|> _) >>= _ from sat.runN_eq_some hnext hc ▸ rfl

/-- After a digit, a pp-number is the run of its rest. -/
theorem ppNumber_runN {s t : ρ} {c : Char} {n : Nat} (hnext : next? s = some (c, t))
    (hc : Digit c) : some (ppNumberTail t (n + 1)) = ppNumber.runN s n :=
  show _ = ((sat Digit).runN s n <|> _) >>= _ from sat.runN_eq_some hnext hc ▸ rfl

/-- An identifier starts with a nondigit or a backslash. -/
theorem not_mem_identifier_first {c : Char} (hnd : ¬Nondigit c) (hbs : c ≠ '\\') :
    ¬identifier.first.Mem c :=
  (by decide : identifier.first = [('_', '_'), ('a', 'z'), ('A', 'Z'), ('\\', '\\')]) ▸ fun
    | ⟨_, .head _, h⟩ => hnd (.inl (Char.le_antisymm h.2 h.1))
    | ⟨_, .tail _ (.head _), h⟩ => hnd (.inr (.inl h))
    | ⟨_, .tail _ (.tail _ (.head _)), h⟩ => hnd (.inr (.inr h))
    | ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h⟩ => hbs (Char.le_antisymm h.2 h.1)

/-- A pp-number starts with a digit or `.`. -/
theorem not_mem_ppNumber_first {c : Char} (hd : ¬Digit c) (hdot : c ≠ '.') :
    ¬ppNumber.first.Mem c :=
  (by decide : ppNumber.first = [('0', '9'), ('.', '.')]) ▸ fun
    | ⟨_, .head _, h⟩ => hd h
    | ⟨_, .tail _ (.head _), h⟩ => hdot (Char.le_antisymm h.2 h.1)

/-- **First-character dispatch lexes as the longest match**: `nonOtherRunN` runs as
`nonOtherSpec`. In each case of `step`, the lexers it skips cannot start with `c`. -/
public
theorem nonOtherRunN_eq (s : ρ) (n : Nat) : nonOtherSpec.runN s n = nonOtherRunN s n :=
  have pl {a a' b b'} : a = a' → b = b' → pickLonger a b = pickLonger a' b' | rfl, rfl => rfl
  have pl' {a a'} : ∀ {b}, a = a' → b = none → pickLonger a b = a' | _, rfl, rfl => pickLonger_none_right a
  show _ = next? s >>= _ from
  match hnext : next? s with
  | none =>
    have eof {L} (f : Lexer L) (hn : f.nullable = false := by rfl) : f.runN s n = none :=
      runN_eq_none_of_eof f hn hnext
    pl (pl (eof identifier) (pl (eof characterConstant) (eof stringLiteral))) (pl (eof ppNumber) (eof punctuator))
  | some (c, t) =>
    have no {L} (f : Lexer L) (h : ¬f.first.Mem c) (hn : f.nullable = false := by rfl) : f.runN s n = none :=
      runN_eq_none_of_not_first f hn hnext h
    have disj {L} (f : Lexer L) {p} [CharClass p] (h : p c) (hn : f.nullable = false := by rfl)
        (hd : (CharClass.ranges p).Disjoint f.first := by decide +kernel) : f.runN s n = none :=
      no f (CharSet.Disjoint.elim hd (CharClass.mem c h)) hn
    have disjEq {L} (f : Lexer L) {d : Char} (h : c = d) (hn : f.nullable = false := by rfl)
        (hd : CharSet.Disjoint [(d, d)] f.first := by decide +kernel) : f.runN s n = none :=
      disj f (p := (· = d)) h hn hd
    show _ = ite _ _ _ from
    if h1 : c = 'u' ∨ c = 'U' ∨ c = 'L' then ite_eq_left h1 ▸
      have hnd : Nondigit c := h1.elim (· ▸ by decide) (·.elim (· ▸ by decide) (· ▸ by decide))
      pl' (pl (identifier_runN hnext hnd).symm rfl) (pl (disj ppNumber hnd) (disj punctuator hnd))
    else ite_eq_right h1 ▸
    have noLit {L} (f : Lexer L) (q : Char) (hq : c ≠ q) (hn : f.nullable = false := by rfl)
        (h : ∀ r ∈ f.first, r.1 = r.2 ∧ decide ((r.1 = 'u' ∨ r.1 = 'U' ∨ r.1 = 'L') ∨ r.1 = q) := by decide) :
        f.runN s n = none :=
      no f (fun hm => hq $ Or.resolve_left (of_decide_eq_true $
        hm.singletons (fun d => decide ((d = 'u' ∨ d = 'U' ∨ d = 'L') ∨ d = q)) h) h1) hn
    if h2 : Nondigit c then ite_eq_left h2 ▸
      pl (pl (identifier_runN hnext h2).symm
        (pl (noLit characterConstant '\'' (CharClass.ne h2)) (noLit stringLiteral '"' (CharClass.ne h2))))
        (pl (disj ppNumber h2) (disj punctuator h2))
    else ite_eq_right h2 ▸
    if h3 : c = '\\' then ite_eq_left h3 ▸
      pl' (pl' rfl (pl (disjEq characterConstant h3) (disjEq stringLiteral h3)))
        (pl (disjEq ppNumber h3) (disjEq punctuator h3))
    else ite_eq_right h3 ▸
    have hi := no identifier (not_mem_identifier_first h2 h3)
    if h4 : Digit c then ite_eq_left h4 ▸
      pl (pl hi (pl (disj characterConstant h4) (disj stringLiteral h4)))
        (pl (ppNumber_runN hnext h4).symm (disj punctuator h4))
    else ite_eq_right h4 ▸
    if h5 : c = '.' then ite_eq_left h5 ▸
      show _ = pickLonger none _ from
      pl (pl hi (pl (disjEq characterConstant h5) (disjEq stringLiteral h5))) rfl
    else ite_eq_right h5 ▸
    have hp := no ppNumber (not_mem_ppNumber_first h4 h5)
    if h6 : c = '"' then ite_eq_left h6 ▸
      pl' (pl hi (pl (disjEq characterConstant h6) rfl)) (pl hp (disjEq punctuator h6))
    else ite_eq_right h6 ▸
    have hs := noLit stringLiteral '"' h6
    if h7 : c = '\'' then ite_eq_left h7 ▸
      pl' (pl hi (pl' rfl hs)) (pl hp (disjEq punctuator h7))
    else ite_eq_right h7 ▸
      pl (pl hi (pl (noLit characterConstant '\'' h7) hs)) (pl hp (Trie.runN_of_next? (by decide) hnext))

/-- `nonOtherSpec`, run by first-character dispatch. -/
@[expose, inline]
public
def nonOther : Lexer NonOther := nonOtherSpec.refineRunN nonOtherRunN nonOtherRunN_eq

public
theorem lang_false {w} : (orFallback nonOther OtherChar).Lang w ↔ PreprocessingToken false w where
  mp
    | .inl $ .inl $ .inl h        => .identifier         w h
    | .inl $ .inl $ .inr $ .inl h => .character_constant w h
    | .inl $ .inl $ .inr $ .inr h => .string_literal     w h
    | .inl $ .inr $ .inl h        => .pp_number          w h
    | .inl $ .inr $ .inr h        => .punctuator         w h
    | .inr $ ⟨c, h, e⟩            => e.symm.subst $ .other c $ OtherChar.iff.mp h
  mpr
    | .identifier         _ h => .inl $ .inl $ .inl h
    | .character_constant _ h => .inl $ .inl $ .inr $ .inl h
    | .string_literal     _ h => .inl $ .inl $ .inr $ .inr h
    | .pp_number          _ h => .inl $ .inr $ .inl h
    | .punctuator         _ h => .inl $ .inr $ .inr h
    | .other              c h => .inr ⟨c, OtherChar.iff.mpr h, rfl⟩

/-- The tokens other than header names: `nonOther`, or else one `OtherChar`. -/
@[expose, inline]
public
def withoutHeader : Lexer (PreprocessingToken false) :=
  (orFallback nonOther OtherChar).subst fun _ => lang_false

public
theorem lang_true {w} : (longest headerName withoutHeader).Lang w ↔ PreprocessingToken true w where
  mp
    | .inl h                         => .header_name        w h rfl
    | .inr $ .identifier         w h => .identifier         w h
    | .inr $ .pp_number          w h => .pp_number          w h
    | .inr $ .character_constant w h => .character_constant w h
    | .inr $ .string_literal     w h => .string_literal     w h
    | .inr $ .punctuator         w h => .punctuator         w h
    | .inr $ .other              c h => .other              c h
  mpr
    | .header_name      _ h _ => .inl h
    | .identifier         w h => .inr $ .identifier w h
    | .pp_number          w h => .inr $ .pp_number w h
    | .character_constant w h => .inr $ .character_constant w h
    | .string_literal     w h => .inr $ .string_literal w h
    | .punctuator         w h => .inr $ .punctuator w h
    | .other              c h => .inr $ .other c h

/-- Header names and the other tokens, by longest match.

**DD 6.4p4** `Behavior.longestOverHeader`: `"a\"b"` is a string literal, though `"a\"` is a
header name. -/
@[expose, inline]
public
def withHeader : Lexer (PreprocessingToken true) :=
  (longest headerName withoutHeader).subst fun _ => lang_true

end FiniteStream.Lexer.preprocessingToken

/-- The verified lexer for preprocessing tokens, recognizing header names if `header`. -/
@[expose, inline]
public
def FiniteStream.Lexer.preprocessingToken : ∀ header, Lexer (PreprocessingToken header)
  | false => preprocessingToken.withoutHeader
  | true => preprocessingToken.withHeader

namespace FiniteStream.Lexer.preprocessingToken

variable {ρ : Type} [FiniteStream ρ Char] (header : Bool) (origin : ρ) (c : Char) (t : ρ)

/-- The next preprocessing token at `origin`: "the longest sequence of characters that could
constitute a preprocessing token" (§6.4p4), by `Lexeme.take_offset` and `Lexeme.le_offset`. -/
@[specialize]
public
def lexeme? : Option (Lexeme (PreprocessingToken header) origin) :=
  -- Each branch names its lexer, so that its `runN` specializes to `ρ`.
  match header with | false => withoutHeader.lexeme? origin | true => withHeader.lexeme? origin

public
theorem lexeme?_eq : lexeme? header origin = (preprocessingToken header).lexeme? origin :=
  header.rec rfl rfl

/-- `withHeader.lexeme?`, kept a call: header names are rare, and the scanner's loop that calls
this stays small without a copy of `withHeader` inside it. -/
@[expose, noinline, specialize]
public
def withHeaderCold : Option (Lexeme (PreprocessingToken true) origin) :=
  withHeader.lexeme? origin

/-- Past its first character `c`, `withoutHeader` is `step`, or else `c` alone. -/
public
theorem withoutHeader_runN_eq : next? origin = some (c, t) →
    withoutHeader.runN origin 0 = (step origin c t 0 <|> if OtherChar c then some (t, 1) else none) :=
  congrArg fun o =>
    (o >>= fun (c, t) => step origin c t 0) <|>
    (o >>= fun (c, t) => if OtherChar c then some (t, 1) else none)

/-- `lexeme?` for a caller that has read the first character, `c`, with `t` after it. Without
header names, it goes straight to `step`. -/
@[expose, specialize]
public
def lexemeFrom? (hnext : next? origin = some (c, t)) :
    Option (Lexeme (PreprocessingToken header) origin) :=
  match header with
  | false => withoutHeader.lexemeOf origin _ (withoutHeader_runN_eq origin c t hnext)
  | true => withHeaderCold origin

public
theorem lexemeFrom?_eq (hnext : next? origin = some (c, t)) :
    lexemeFrom? header origin c t hnext = lexeme? header origin :=
  match header with
  | false => withoutHeader.lexemeOf_eq _ _
  | true => rfl

end FiniteStream.Lexer.preprocessingToken

namespace PreprocessingToken

open FiniteStream.Lexer (preprocessingToken)

public
theorem not_nil {header : Bool} : ¬PreprocessingToken header [] :=
  (preprocessingToken header).not_nil (header.rec rfl rfl)

/-! ## Decision procedures -/

variable {ρ : Type} [FiniteStream ρ Char]

/-- Whether all of `s` is a preprocessing token. Instances call this rather than
`(preprocessingToken header).accepts` because the compiler does not specialize inside an instance
body. -/
@[expose, specialize]
public
def accepts (header : Bool) (s : ρ) : Bool :=
  match header with
  | false => preprocessingToken.withoutHeader.accepts s
  | true => preprocessingToken.withHeader.accepts s

variable (header : Bool) (s : ρ)

public
theorem accepts_eq : (FiniteStream.Lexer.preprocessingToken header).accepts s = accepts header s :=
  header.rec rfl rfl

public
instance : Decidable (PreprocessingToken header (FiniteStream.toList s)) :=
  decidable_of_iff (accepts header s)
  $ (accepts_eq header s).subst (motive := (· = true ↔ _))
  $ (preprocessingToken header).accepts_iff s

public
instance : DecidablePred (PreprocessingToken header) :=
  fun w => inferInstanceAs $ Decidable $ PreprocessingToken header $ FiniteStream.toList w

end PreprocessingToken
