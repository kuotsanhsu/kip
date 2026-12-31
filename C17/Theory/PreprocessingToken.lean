module

public import C17.Decidable.PreprocessingToken
public import C17.Theory.Grammar

/-! ## What words start and continue with

Which characters each kind of preprocessing token starts with, and which an identifier or a
preprocessing number can hold: what a reader needs to know where a token must end. -/

namespace HeaderName

public
theorem head {w} : HeaderName w → ∃ c ∈ w.head?, c = '<' ∨ c = '"'
  | .angle .. => ⟨_, rfl, .inl rfl⟩ | .quote .. => ⟨_, rfl, .inr rfl⟩

end HeaderName

public
theorem HexQuad.chars {q} : HexQuad q → ∀ y ∈ q, HexadecimalDigit y
  | .mk _ _ _ _ ha hb hc hd => by simp [ha, hb, hc, hd]

public
theorem UniversalCharacterName.chars {w} :
    UniversalCharacterName w → ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
  | .u _ h => List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_cons.mpr
      ⟨.inr (.inl (by decide)), fun y hy => .inr (.inr (h.chars y hy))⟩⟩
  | .U _ _ h₁ h₂ => List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_cons.mpr
      ⟨.inr (.inl (by decide)), List.forall_mem_append.mpr
        ⟨fun y hy => .inr (.inr (h₁.chars y hy)), fun y hy => .inr (.inr (h₂.chars y hy))⟩⟩⟩

public
theorem IdentifierNondigit.chars :
    ∀ {n}, IdentifierNondigit n → ∀ y ∈ n, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
  | _, .inl ⟨_, hc, rfl⟩ => List.forall_mem_singleton.mpr (.inr (.inl hc))
  | _, .inr h => h.chars

namespace Identifier

/-- The left recursion of *identifier*, read as an *identifier-nondigit* and a run. -/
public
theorem iff_concat {w} : Identifier w ↔
    Concat IdentifierNondigit (Star fun v => IdentifierNondigit v ∨ Single Digit v) w where
  mp h := h.rec (fun _ hn => .base hn) (fun _ _ _ hn ih => ih.snoc (.inl hn))
    fun _ d _ hd ih => ih.snoc (.inr ⟨d, hd, rfl⟩)
  mpr := Concat.foldl nondigit fun s _ hs ht => match ht with
    | .inl hn => .tail_nondigit s _ hs hn
    | .inr ⟨d, hd, e⟩ => Eq.subst (motive := fun v => Identifier (s ++ v)) e.symm
        (.tail_digit s d hs hd)

public
theorem chars {w} : Identifier w → ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
  | .nondigit _ h => h.chars
  | .tail_nondigit _ _ hs h => List.forall_mem_append.mpr ⟨hs.chars, h.chars⟩
  | .tail_digit _ _ hs h =>
    List.forall_mem_append.mpr ⟨hs.chars, List.forall_mem_singleton.mpr (.inr (.inr (.digit h)))⟩

public
theorem head {w} : Identifier w → ∃ c ∈ w.head?, Nondigit c ∨ c = '\\'
  | .nondigit _ (.inl ⟨c, hc, rfl⟩) => ⟨c, rfl, .inl hc⟩
  | .nondigit _ (.inr (.u ..)) | .nondigit _ (.inr (.U ..)) => ⟨_, rfl, .inr rfl⟩
  | .tail_nondigit _ _ hs _ | .tail_digit _ _ hs _ =>
    match hs.head with | ⟨c, hc, h⟩ => ⟨c, List.mem_head?_append hc, h⟩

/-- Letters, digits and `_` after an identifier extend it. -/
public
theorem append {u} : ∀ {w}, Identifier u → (∀ y ∈ w, Nondigit y ∨ Digit y) → Identifier (u ++ w)
  | [], hu, _ => Eq.subst (motive := Identifier) u.append_nil.symm hu
  | y :: w, hu, hw =>
    have hy : Identifier (u ++ [y]) := (hw y (.head _)).elim
      (fun h => .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)) (fun h => .tail_digit _ _ hu h)
    Eq.subst (motive := Identifier) (u.append_assoc [y] w) (hy.append fun z hz => hw z (.tail _ hz))

end Identifier

namespace CharacterConstant

public
theorem head {w} : CharacterConstant w → ∃ c ∈ w.head?, c = 'L' ∨ c = 'u' ∨ c = 'U' ∨ c = '\''
  | .mk none .. => ⟨_, rfl, .inr (.inr (.inr rfl))⟩
  | .mk (some ⟨c, hc⟩) .. => ⟨c, rfl, hc.imp_right (·.imp_right .inl)⟩

public
theorem split {w} :
    CharacterConstant w → ∃ p r, (∀ y ∈ p, y = 'L' ∨ y = 'u' ∨ y = 'U') ∧ w = p ++ '\'' :: r
  | .mk none .. => ⟨[], _, nofun, rfl⟩
  | .mk (some ⟨c, hc⟩) .. => ⟨[c], _, List.forall_mem_singleton.mpr hc, rfl⟩

end CharacterConstant

namespace StringLiteral

public
theorem head {w} : StringLiteral w → ∃ c ∈ w.head?, c = 'u' ∨ c = 'U' ∨ c = 'L' ∨ c = '"'
  | .mk none _ => ⟨_, rfl, .inr (.inr (.inr rfl))⟩
  | .mk (some ⟨_, .u8⟩) _ | .mk (some ⟨_, .u⟩) _ => ⟨_, rfl, .inl rfl⟩
  | .mk (some ⟨_, .U⟩) _ => ⟨_, rfl, .inr (.inl rfl)⟩
  | .mk (some ⟨_, .L⟩) _ => ⟨_, rfl, .inr (.inr (.inl rfl))⟩

public
theorem split {w} :
    StringLiteral w → ∃ p r, (∀ y ∈ p, y = 'u' ∨ y = '8' ∨ y = 'U' ∨ y = 'L') ∧ w = p ++ '"' :: r
  | .mk none _ => ⟨[], _, nofun, rfl⟩
  | .mk (some ⟨_, .u8⟩) _ => ⟨_, _, by simp, rfl⟩
  | .mk (some ⟨_, .u⟩) _ => ⟨_, _, by simp, rfl⟩
  | .mk (some ⟨_, .U⟩) _ => ⟨_, _, by simp, rfl⟩
  | .mk (some ⟨_, .L⟩) _ => ⟨_, _, by simp, rfl⟩

end StringLiteral

namespace PPNumber

/-- How a pp-number starts, kept when more is appended. -/
theorem head_append {s t : List Char} :
    (∃ c ∈ s.head?, Digit c ∨ (c = '.' ∧ ∃ d ∈ s.tail.head?, Digit d)) →
      ∃ c ∈ (s ++ t).head?, Digit c ∨ (c = '.' ∧ ∃ d ∈ (s ++ t).tail.head?, Digit d)
  | ⟨c, hc, h⟩ => match s, hc with
    | _ :: _, hc => ⟨c, hc, h.imp_right fun ⟨e, d, hd, h⟩ => ⟨e, d, List.mem_head?_append hd, h⟩⟩

public
theorem head {w} :
    PPNumber w → ∃ c ∈ w.head?, Digit c ∨ (c = '.' ∧ ∃ d ∈ w.tail.head?, Digit d)
  | .digit d h => ⟨d, rfl, .inl h⟩
  | .dot_digit d h => ⟨'.', rfl, .inr ⟨rfl, d, rfl, h⟩⟩
  | .tail_digit _ _ hs _ | .tail_nondigit _ _ hs _ | .tail_sign _ _ _ hs _ _ | .tail_dot _ hs =>
    head_append hs.head

public
theorem chars {w} : PPNumber w →
    ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y ∨ y = '.' ∨ y = '+' ∨ y = '-'
  | .digit _ h => List.forall_mem_singleton.mpr (.inr (.inr (.inl (.digit h))))
  | .dot_digit _ h => List.forall_mem_cons.mpr
      ⟨.inr (.inr (.inr (.inl rfl))), List.forall_mem_singleton.mpr (.inr (.inr (.inl (.digit h))))⟩
  | .tail_digit _ _ hs h => List.forall_mem_append.mpr
      ⟨hs.chars, List.forall_mem_singleton.mpr (.inr (.inr (.inl (.digit h))))⟩
  | .tail_nondigit _ _ hs h => List.forall_mem_append.mpr
      ⟨hs.chars, fun y hy => (h.chars y hy).imp_right (·.imp_right .inl)⟩
  | .tail_sign _ e _ hs he hc => List.forall_mem_append.mpr ⟨hs.chars, List.forall_mem_cons.mpr
      ⟨.inr (.inl (match e, he with
        | _, .inl rfl | _, .inr $ .inl rfl | _, .inr $ .inr $ .inl rfl
        | _, .inr $ .inr $ .inr rfl => by decide)),
       List.forall_mem_singleton.mpr (.inr (.inr (.inr (.inr hc))))⟩⟩
  | .tail_dot _ hs => List.forall_mem_append.mpr
      ⟨hs.chars, List.forall_mem_singleton.mpr (.inr (.inr (.inr (.inl rfl))))⟩

/-- Letters, digits, `_` and `.` after a preprocessing number extend it. -/
public
theorem append {u} :
    ∀ {w}, PPNumber u → (∀ y ∈ w, Nondigit y ∨ Digit y ∨ y = '.') → PPNumber (u ++ w)
  | [], hu, _ => Eq.subst (motive := PPNumber) u.append_nil.symm hu
  | y :: w, hu, hw =>
    have hy : PPNumber (u ++ [y]) := match hw y (.head _) with
      | .inl h => .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)
      | .inr $ .inl h => .tail_digit _ _ hu h
      | .inr $ .inr h => Eq.subst (motive := fun c => PPNumber (u ++ [c])) h.symm (.tail_dot _ hu)
    Eq.subst (motive := PPNumber) (u.append_assoc [y] w) (hy.append fun z hz => hw z (.tail _ hz))

end PPNumber

/-! The lists below are spelled in characters, not strings: `decide` reads them as they are, where
from a string the kernel would decode UTF-8 again in every proof. -/

/-- The punctuators of `punctuators`, as words. -/
@[expose]
public
def punctuatorWords : List (List Char) :=
  [['['], [']'], ['('], [')'], ['{'], ['}'], ['.'], ['-', '>'],
   ['+', '+'], ['-', '-'], ['&'], ['*'], ['+'], ['-'], ['~'], ['!'],
   ['/'], ['%'], ['<', '<'], ['>', '>'], ['<'], ['>'], ['<', '='], ['>', '='], ['=', '='],
   ['!', '='], ['^'], ['|'], ['&', '&'], ['|', '|'],
   ['?'], [':'], [';'], ['.', '.', '.'],
   ['='], ['*', '='], ['/', '='], ['%', '='], ['+', '='], ['-', '='], ['<', '<', '='],
   ['>', '>', '='], ['&', '='], ['^', '='], ['|', '='],
   [','], ['#'], ['#', '#'],
   ['<', ':'], [':', '>'], ['<', '%'], ['%', '>'], ['%', ':'], ['%', ':', '%', ':']]

theorem punctuators_toList : punctuators.map String.toList = punctuatorWords := by decide +kernel

/-- The characters punctuators start with: each is a punctuator by itself. -/
@[expose]
public
def punctuatorHeads : List Char :=
  ['[', ']', '(', ')', '{', '}', '.', '-', '+', '&', '*', '~', '!', '/', '%', '<', '>', '^', '|',
   '?', ':', ';', '=', ',', '#']

/-- The punctuators that no punctuator continues. -/
@[expose]
public
def soloPunctuators : List Char := ['[', ']', '(', ')', '{', '}', '~', ',', ';']

namespace Punctuator

public
theorem iff_mem {w} : Punctuator w ↔ w ∈ punctuatorWords :=
  iff_of_eq (congrArg (w ∈ ·) punctuators_toList)

/-- A punctuator of `punctuators`, as a word. -/
public
theorem toList_mem {p} (h : p ∈ punctuators) : p.toList ∈ punctuatorWords :=
  iff_mem.mp (List.mem_map_of_mem h)

public
theorem head {w} (h : Punctuator w) : ∀ c ∈ w.head?, c ∈ punctuatorHeads :=
  (by decide +kernel : ∀ p ∈ punctuatorWords, ∀ c ∈ p.head?, c ∈ punctuatorHeads) _ (iff_mem.mp h)

public
theorem single {c} (h : c ∈ punctuatorHeads) : Punctuator [c] :=
  iff_mem.mpr ((by decide +kernel : ∀ c ∈ punctuatorHeads, [c] ∈ punctuatorWords) c h)

/-- A punctuator that no punctuator continues: `[ ] ( ) { } ~ , ;`. -/
public
theorem solo {c w} (hc : c ∈ soloPunctuators) (h : Punctuator (c :: w)) : w = [] :=
  List.length_eq_zero_iff.mp (Nat.succ.inj ((by decide +kernel : ∀ p ∈ punctuatorWords,
    ∀ c ∈ p.head?, c ∈ soloPunctuators → p.length = 1) _ (iff_mem.mp h) c rfl hc))

end Punctuator

/-! ### Escape sequences and literals -/

theorem Plus.mem_single {p : Char → Prop} {s} : Plus (Single p) s → ∀ c ∈ s, p c
  | .single _ ⟨_, hc, rfl⟩, _, .head _ => hc
  | .tail _ _ h ⟨_, hc, rfl⟩, d, hd => (List.mem_append.mp hd).elim (h.mem_single d)
      fun hd => Eq.subst (motive := p) (List.eq_of_mem_singleton hd).symm hc

public
theorem HexadecimalEscapeSequence.backslash {w} : HexadecimalEscapeSequence w → ∃ r, w = '\\' :: r
  | .head .. => ⟨_, rfl⟩
  | .tail _ d h _ => match h.backslash with
    | ⟨r, e⟩ => ⟨r ++ [d], congrArg (· ++ [d]) e⟩

/-- Every escape sequence starts with a backslash. -/
public
theorem EscapeSequence.backslash : ∀ {w}, EscapeSequence w → ∃ r, w = '\\' :: r
  | _, .simple _ ⟨_, _, rfl⟩ => ⟨[_], rfl⟩
  | _, .octal _ (.one ..) | _, .octal _ (.two ..) | _, .octal _ (.three ..)
  | _, .ucn _ (.u ..) | _, .ucn _ (.U ..) => ⟨_, rfl⟩
  | _, .hex _ h => h.backslash

namespace Star

/-- Characters other than `q`, and escape sequences, one after another: there a `q` follows a
backslash, so it is not after characters none of which is a backslash. -/
theorem quote_escaped {P : Char → Prop} {q : Char} (hq : ¬P q) (hb : q ≠ '\\') :
    ∀ {z}, Star (fun u => Single P u ∨ EscapeSequence u) z →
      ∀ w y, z = w ++ q :: y → (∀ c ∈ w, c ≠ '\\') → False
  | _, .nil, [], _, e, _ | _, .nil, _ :: _, _, e, _ => nomatch e
  | _, .cons u v hu hv, w, y, e, hw => match List.append_eq_append_iff.mp e with
    | .inl ⟨a, e₁, e₂⟩ => hv.quote_escaped hq hb a y e₂ fun c hc =>
      hw c (Eq.subst (motive := (c ∈ ·)) e₁.symm (List.mem_append_right _ hc))
    | .inr ⟨[], _, e₂⟩ =>
      hv.quote_escaped hq hb [] y e₂.symm nofun
    | .inr ⟨_ :: _, e₁, e₂⟩ => match hu, w, List.cons.inj e₂ with
      | .inl ⟨_, hc, e'⟩, [], ⟨e₃, _⟩ =>
        hq (Eq.subst (motive := P) ((List.cons.inj (e'.symm.trans e₁)).1.trans e₃.symm) hc)
      | .inl ⟨_, _, e'⟩, _ :: _, _ =>
        nomatch (List.append_eq_nil_iff.mp (List.cons.inj (e'.symm.trans e₁)).2.symm).2
      | .inr he, w, ⟨e₃, _⟩ => match he.backslash, w with
        | ⟨_, e'⟩, [] => hb ((List.cons.inj (e'.symm.trans e₁)).1.trans e₃.symm).symm
        | ⟨_, e'⟩, v :: _ => hw v (.head _) (List.cons.inj (e'.symm.trans e₁)).1.symm

/-- Characters of `P` alone are words of `Star (Single P ∨ L)`, one character each. -/
public
theorem of_chars {P : Char → Prop} {L : List Char → Prop} {w} (h : ∀ c ∈ w, P c) :
    Star (fun u => Single P u ∨ L u) w :=
  match w with
  | [] => .nil
  | c :: w => .cons [c] w (.inl ⟨c, h c (.head w), rfl⟩) (of_chars fun d hd => h d (hd.tail c))

end Star

/-- Neither a plain character nor an escape sequence is empty. -/
public
theorem EscapeSequence.not_nil {P : Char → Prop} : ¬(Single P [] ∨ EscapeSequence []) :=
  fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e) fun h => match h.backslash with | ⟨_, e⟩ => nomatch e

/-- A string literal of characters that need no escape. -/
public
theorem StringLiteral.of_chars {w} (hw : ∀ c ∈ w, c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') :
    StringLiteral ('"' :: (w ++ ['"'])) :=
  match w with
  | [] => .mk none none
  | c :: w => .mk none (some ⟨c :: w,
      (Plus.iff_star' EscapeSequence.not_nil).mpr ⟨Star.of_chars hw, nofun⟩⟩)

/-- A character constant of characters that need no escape, at least one. -/
public
theorem CharacterConstant.of_chars {w} (hw : ∀ c ∈ w, c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n')
    (hn : w ≠ []) : CharacterConstant ('\'' :: (w ++ ['\''])) :=
  .mk none w $ (Plus.iff_star' EscapeSequence.not_nil).mpr ⟨Star.of_chars hw, hn⟩

/-! ## Where preprocessing tokens end

What a reader needs to know that a token ends: no preprocessing token goes on past a certain
character. These are the facts the fast path of phase 3 rests on. -/

namespace PreprocessingToken

variable {header : Bool}

/-- A word `v ++ e :: x`, all of `v` in `P`, and `e` neither in `P` nor `q`, is not `p ++ q :: r`
with all of `p` in `P`: the first `q` is not where it would have to be. -/
theorem split_absurd {P : Char → Prop} {v e x p q r} (hv : ∀ y ∈ v, P y) (he : ¬P e)
    (heq : e ≠ q) (hq : ¬P q) (hp : ∀ y ∈ p, P y) (h : v ++ e :: x = p ++ q :: r) : False :=
  match List.append_eq_append_iff.mp h with
  | .inl ⟨[], _, e₂⟩ => heq (List.cons.inj e₂).1
  | .inl ⟨y :: _, e₁, e₂⟩ => he (hp _ (Eq.subst (motive := (· ∈ p)) (List.cons.inj e₂).1.symm
      (Eq.subst (motive := (y ∈ ·)) e₁.symm (List.mem_append_right _ (.head _)))))
  | .inr ⟨[], _, e₂⟩ => heq (List.cons.inj e₂).1.symm
  | .inr ⟨y :: _, e₁, e₂⟩ => hq (hv _ (Eq.subst (motive := (· ∈ v)) (List.cons.inj e₂).1.symm
      (Eq.subst (motive := (y ∈ ·)) e₁.symm (List.mem_append_right _ (.head _)))))

/-- Cases on a preprocessing token by its first character `a`: one hypothesis for each kind of
token, given what that kind tells about `a`. The proofs below that a token ends rule out each kind
in turn. -/
theorem elim_cons {a v} {P : Prop} (h : PreprocessingToken header (a :: v))
    (hh : header → a = '<' ∨ a = '"' → HeaderName (a :: v) → P)
    (hi : Nondigit a ∨ a = '\\' → Identifier (a :: v) → P)
    (hn : Digit a ∨ a = '.' → PPNumber (a :: v) → P)
    (hc : (a = 'L' ∨ a = 'u' ∨ a = 'U' ∨ a = '\'') → CharacterConstant (a :: v) → P)
    (hs : (a = 'u' ∨ a = 'U' ∨ a = 'L' ∨ a = '"') → StringLiteral (a :: v) → P)
    (hp : a ∈ punctuatorHeads → Punctuator (a :: v) → P)
    (ho : v = [] → ¬WhiteSpace a ∧ ¬Punctuator [a] → P) : P :=
  match h with
  | .header_name _ h hb => hh hb (match h.head with | ⟨_, rfl, h'⟩ => h') h
  | .identifier _ h => hi (match h.head with | ⟨_, rfl, h'⟩ => h') h
  | .pp_number _ h => hn (match h.head with | ⟨_, rfl, h'⟩ => h'.imp_right (·.1)) h
  | .character_constant _ h => hc (match h.head with | ⟨_, rfl, h'⟩ => h') h
  | .string_literal _ h => hs (match h.head with | ⟨_, rfl, h'⟩ => h') h
  | .punctuator _ h => hp (h.head a rfl) h
  | .other _ ⟨hw, _, _, _, _, _, np⟩ => ho rfl ⟨hw, np⟩

/-- No preprocessing token starts with white space. -/
public
theorem not_whiteSpace {a v} (h : PreprocessingToken header (a :: v)) (ha : WhiteSpace a) : False :=
  match a, ha with
  | _, .space | _, .horizontalTab | _, .newLine | _, .verticalTab | _, .formFeed =>
    elim_cons h (fun _ h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
      (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
      (fun h _ => absurd h (by decide)) (fun _ h => h.left (by decide))

/-- **An identifier ends** before a character that continues no identifier and is no quote (a quote
could make it an encoding prefix). -/
public
theorem identifier_stop {a w e x}
    (ha : Nondigit a ∧ ¬Digit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '.')
    (hw : ∀ y ∈ w, Nondigit y ∨ Digit y)
    (he : ¬Nondigit e ∧ ¬HexadecimalDigit e ∧ e ≠ '\\' ∧ e ≠ '\'' ∧ e ≠ '"') :
    ¬PreprocessingToken header (a :: w ++ e :: x) := fun h =>
  have hv : ∀ y ∈ a :: w, Nondigit y ∨ Digit y
    | _, .head _ => .inl ha.1
    | y, .tail _ hy => hw y hy
  have hne : ¬(Nondigit e ∨ Digit e) := fun h => h.elim he.1 fun hd => he.2.1 (.digit hd)
  elim_cons h (fun _ h _ => h.elim ha.2.2.2.1 ha.2.2.2.2.1)
    (fun _ hi => match hi.chars e (List.mem_cons_of_mem _ (List.mem_append_right _ (.head _))) with
      | .inl h => he.2.2.1 h | .inr $ .inl h => he.1 h | .inr $ .inr h => he.2.1 h)
    (fun h _ => h.elim ha.2.1 ha.2.2.2.2.2)
    (fun _ hc => match hc.split with
      | ⟨_, _, hp, e'⟩ => split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.1
          (by decide) (fun y hy => match y, hp y hy with
            | _, .inl rfl | _, .inr $ .inl rfl | _, .inr $ .inr rfl => by decide) e')
    (fun _ hs => match hs.split with
      | ⟨_, _, hp, e'⟩ => split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.2
          (by decide) (fun y hy => match y, hp y hy with
            | _, .inl rfl | _, .inr $ .inl rfl | _, .inr $ .inr $ .inl rfl
            | _, .inr $ .inr $ .inr rfl => by decide) e')
    (fun h _ => ha.2.2.1 h) (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-- **A preprocessing number ends** before a character that continues none: no letter, digit,
`_`, `.`, `\`, or sign. -/
public
theorem number_stop {a w e x}
    (ha : Digit a ∧ ¬Nondigit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧ a ≠ '\\' ∧
      a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (he : ¬(e = '\\' ∨ Nondigit e ∨ HexadecimalDigit e ∨ e = '.' ∨ e = '+' ∨ e = '-')) :
    ¬PreprocessingToken header (a :: w ++ e :: x) := fun h =>
  elim_cons h (fun _ h _ => h.elim ha.2.2.2.1 ha.2.2.2.2.1)
    (fun h _ => h.elim ha.2.1 ha.2.2.2.2.2.2.1)
    (fun _ hp => he (hp.chars e (List.mem_cons_of_mem _ (List.mem_append_right _ (.head _)))))
    (fun _ _ => by simp_all) (fun _ _ => by simp_all) (fun h _ => ha.2.2.1 h)
    (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-- **From a punctuator's first character, only punctuators start** — but for `<`, `.` and `/`. -/
public
theorem punctuator_of {a v}
    (ha : a ∈ punctuatorHeads ∧ ¬Nondigit a ∧ ¬HexadecimalDigit a ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧
      a ≠ '.' ∧ a ≠ '\\' ∧ a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (h : PreprocessingToken header (a :: v)) : Punctuator (a :: v) :=
  elim_cons h (fun _ h _ => (h.elim ha.2.2.2.1 ha.2.2.2.2.1).elim)
    (fun h _ => (h.elim ha.2.1 ha.2.2.2.2.2.2.2.1).elim)
    (fun h _ => (h.elim (fun hd => ha.2.2.1 (.digit hd)) ha.2.2.2.2.2.2.1).elim)
    (fun _ _ => by simp_all) (fun _ _ => by simp_all)
    (fun _ hp => hp) (fun _ np => (np.right (Punctuator.single ha.1)).elim)

/-! ### Literals

A quote that ends a literal cannot sit inside a longer one: within the characters of a literal a
quote follows a backslash. -/

/-- The quote that ends `s` and then `q`: if `s ++ [q]` is `w ++ q :: c :: x`, that `q` is in
`s`. -/
theorem split_quote {s w x : List Char} {q c} (e : s ++ [q] = w ++ q :: c :: x) :
    ∃ b, s = w ++ q :: b :=
  match List.append_eq_append_iff.mp e with
  | .inl ⟨[], _, e₂⟩ => nomatch (List.cons.inj e₂).2
  | .inl ⟨_ :: _, _, e₂⟩ => nomatch (List.append_eq_nil_iff.mp (List.cons.inj e₂).2.symm).2
  | .inr ⟨[], _, e₂⟩ => nomatch (List.cons.inj e₂).2
  | .inr ⟨_ :: b, e₁, e₂⟩ =>
    ⟨b, Eq.subst (motive := fun d => s = w ++ d :: b) (List.cons.inj e₂).1.symm e₁⟩

/-- **A string literal ends at its closing quote**, when no backslash comes before it: no
preprocessing token goes on past it, header names included. -/
public
theorem string_stop {w c x} (hw : ∀ y ∈ w, y ≠ '"' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('"' :: (w ++ ['"']) ++ c :: x) := fun h =>
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  have e : ∀ {s : List Char}, '"' :: (s ++ ['"']) = '"' :: (w ++ ['"']) ++ c :: x →
      ∃ b, s = w ++ '"' :: b := fun e' =>
    split_quote ((List.cons.inj e').2.trans (List.append_assoc ..))
  elim_cons h
    (fun _ _ hn => (fun (u : List Char) (hu : u = '"' :: (w ++ ['"']) ++ c :: x)
        (hn : HeaderName u) =>
      match hn, hu with
      | .angle .., hu => absurd (List.cons.inj hu).1 (by decide)
      | .quote s hs, hu => match e hu with
        | ⟨_, es⟩ => (hs.mem_single '"' (Eq.subst (motive := ('"' ∈ ·)) es.symm
            (List.mem_append_right _ (.head _)))).2 rfl) _ rfl hn)
    (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
    (fun h _ => absurd h (by decide))
    (fun _ hs => (fun (u : List Char) (hu : u = '"' :: (w ++ ['"']) ++ c :: x)
        (hs : StringLiteral u) =>
      match hs, hu with
      | .mk none none, hu => match e hu with
        | ⟨_, e'⟩ => nomatch (List.append_eq_nil_iff.mp e'.symm).2
      | .mk none (some ⟨_, hs⟩), hu => match e hu, Plus.iff_star.mp hs with
        | ⟨_, es⟩, ⟨u₁, v₁, hu₁, hv₁, e₁⟩ =>
          Star.quote_escaped (P := fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
            (.cons u₁ v₁ hu₁ hv₁) w _ (e₁.symm.trans es) hb
      | .mk (some ⟨_, .u8⟩) _, hu | .mk (some ⟨_, .u⟩) _, hu | .mk (some ⟨_, .U⟩) _, hu
      | .mk (some ⟨_, .L⟩) _, hu => absurd (List.cons.inj hu).1 (by decide)) _ rfl hs)
    (fun h _ => absurd h (by decide)) (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-- **A character constant ends at its closing quote**, when no backslash comes before it. -/
public
theorem char_stop {w c x} (hw : ∀ y ∈ w, y ≠ '\'' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('\'' :: (w ++ ['\'']) ++ c :: x) := fun h =>
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  elim_cons h
    (fun _ h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
    (fun h _ => absurd h (by decide))
    (fun _ hc => (fun (u : List Char) (hu : u = '\'' :: (w ++ ['\'']) ++ c :: x)
        (hc : CharacterConstant u) =>
      match hc, hu with
      | .mk none s hs, hu =>
        match split_quote (s := s) (q := '\'') (c := c) (x := x)
            ((List.cons.inj hu).2.trans (List.append_assoc ..)), Plus.iff_star.mp hs with
        | ⟨_, es⟩, ⟨u₁, v₁, hu₁, hv₁, e₁⟩ =>
          Star.quote_escaped (P := fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
            (.cons u₁ v₁ hu₁ hv₁) w _ (e₁.symm.trans es) hb
      | .mk (some ⟨_, .inl rfl⟩) _ _, hu | .mk (some ⟨_, .inr $ .inl rfl⟩) _ _, hu
      | .mk (some ⟨_, .inr $ .inr rfl⟩) _ _, hu => absurd (List.cons.inj hu).1 (by decide))
        _ rfl hc)
    (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
    (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-! ### Punctuators the fast path reads by their first bytes -/

/-- **A `.` alone is a punctuator** when neither a digit nor another `.` follows it: no number
starts there (`. digit`), and the only longer punctuator from `.` is `...`. -/
public
theorem dot_stop {d x} (hd : ¬Digit d) (hne : d ≠ '.') :
    ¬PreprocessingToken header ('.' :: d :: x) := fun h =>
  elim_cons h (fun _ h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
    (fun _ hn => match hn.head with
      | ⟨_, rfl, .inl h⟩ => absurd h (by decide)
      | ⟨_, rfl, .inr ⟨_, _, rfl, h⟩⟩ => hd h)
    (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
    (fun _ hp => hne ((by decide +kernel : ∀ p ∈ punctuatorWords,
      p[0]? = some '.' → ∀ c, p[1]? = some c → c = '.') _ (Punctuator.iff_mem.mp hp) rfl d rfl))
    (fun h _ => nomatch h)

/-- Where header names are not recognized, a token that starts with `<` is a punctuator. -/
public
theorem lt_punctuator {v} (h : PreprocessingToken false ('<' :: v)) : Punctuator ('<' :: v) :=
  elim_cons h (fun h _ _ => nomatch h) (fun h _ => absurd h (by decide))
    (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
    (fun h _ => absurd h (by decide)) (fun _ hp => hp)
    (fun _ np => (np.right (Punctuator.single (by decide))).elim)

end PreprocessingToken
