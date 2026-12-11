module

public import C17.Decidable.PreprocessingToken
public import C17.Theory.Grammar

@[expose] public section

/-! ## What words start and continue with

Which characters each kind of preprocessing token starts with, and which an identifier or a
preprocessing number can hold: what a reader needs to know where a token must end. -/

theorem HeaderName.head {c w} : HeaderName (c :: w) → c = '<' ∨ c = '"'
  | .angle .. => .inl rfl | .quote .. => .inr rfl

theorem HexQuad.chars {q} : HexQuad q → ∀ y ∈ q, HexadecimalDigit y
  | .mk _ _ _ _ ha hb hc hd => by simp [ha, hb, hc, hd]

theorem UniversalCharacterName.chars {w} :
    UniversalCharacterName w → ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
  | .u _ h => List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_cons.mpr
      ⟨.inr (.inl (by decide)), fun y hy => .inr (.inr (h.chars y hy))⟩⟩
  | .U _ _ h₁ h₂ => List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_cons.mpr
      ⟨.inr (.inl (by decide)), List.forall_mem_append.mpr
        ⟨fun y hy => .inr (.inr (h₁.chars y hy)), fun y hy => .inr (.inr (h₂.chars y hy))⟩⟩⟩

theorem IdentifierNondigit.chars :
    ∀ {n}, IdentifierNondigit n → ∀ y ∈ n, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
  | _, .inl ⟨_, hc, rfl⟩ => List.forall_mem_singleton.mpr (.inr (.inl hc))
  | _, .inr h => h.chars

theorem Identifier.chars {w} :
    Identifier w → ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
  | .nondigit _ h => h.chars
  | .tail_nondigit _ _ hs h => List.forall_mem_append.mpr ⟨hs.chars, h.chars⟩
  | .tail_digit _ _ hs h =>
    List.forall_mem_append.mpr ⟨hs.chars, List.forall_mem_singleton.mpr (.inr (.inr (.digit h)))⟩

theorem Identifier.head {w} : Identifier w → ∃ c v, w = c :: v ∧ (Nondigit c ∨ c = '\\')
  | .nondigit _ (.inl ⟨c, hc, rfl⟩) => ⟨c, [], rfl, .inl hc⟩
  | .nondigit _ (.inr (.u ..)) | .nondigit _ (.inr (.U ..)) => ⟨_, _, rfl, .inr rfl⟩
  | .tail_nondigit s _ hs _ | .tail_digit s _ hs _ =>
    match s, hs.head with | _, ⟨c, _, rfl, h⟩ => ⟨c, _, List.cons_append .., h⟩

theorem CharacterConstant.head {w} :
    CharacterConstant w → ∃ c v, w = c :: v ∧ (c = 'L' ∨ c = 'u' ∨ c = 'U' ∨ c = '\'')
  | .mk none .. => ⟨_, _, rfl, by simp⟩
  | .mk (some ⟨c, hc⟩) .. => ⟨c, _, rfl, hc.imp_right (·.imp_right .inl)⟩

theorem StringLiteral.head {w} :
    StringLiteral w → ∃ c v, w = c :: v ∧ (c = 'u' ∨ c = 'U' ∨ c = 'L' ∨ c = '"')
  | .mk none _ => ⟨_, _, rfl, by simp⟩
  | .mk (some ⟨_, h⟩) _ => by cases h <;> exact ⟨_, _, rfl, by simp⟩

theorem PPNumber.head {w} :
    PPNumber w → ∃ c v, w = c :: v ∧ (Digit c ∨ (c = '.' ∧ ∃ d u, v = d :: u ∧ Digit d))
  | .digit d h => ⟨d, [], rfl, .inl h⟩
  | .dot_digit d h => ⟨'.', [d], rfl, .inr ⟨rfl, d, [], rfl, h⟩⟩
  | .tail_digit s _ hs _ | .tail_nondigit s _ hs _ | .tail_sign s _ _ hs _ _ | .tail_dot s hs =>
    match s, hs.head with
    | _, ⟨c, _, rfl, .inl hc⟩ => ⟨c, _, List.cons_append .., .inl hc⟩
    | _, ⟨c, _, rfl, .inr ⟨hc, d, _, rfl, hd⟩⟩ =>
      ⟨c, _, List.cons_append .., .inr ⟨hc, d, _, List.cons_append .., hd⟩⟩

theorem PPNumber.chars {w} : PPNumber w →
    ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y ∨ y = '.' ∨ y = '+' ∨ y = '-'
  | .digit _ h => List.forall_mem_singleton.mpr (.inr (.inr (.inl (.digit h))))
  | .dot_digit _ h => List.forall_mem_cons.mpr
      ⟨.inr (.inr (.inr (.inl rfl))), List.forall_mem_singleton.mpr (.inr (.inr (.inl (.digit h))))⟩
  | .tail_digit _ _ hs h => List.forall_mem_append.mpr
      ⟨hs.chars, List.forall_mem_singleton.mpr (.inr (.inr (.inl (.digit h))))⟩
  | .tail_nondigit _ _ hs h => List.forall_mem_append.mpr
      ⟨hs.chars, fun y hy => (h.chars y hy).imp_right (·.imp_right .inl)⟩
  | .tail_sign _ e _ hs he hc => List.forall_mem_append.mpr ⟨hs.chars, List.forall_mem_cons.mpr
      ⟨.inr (.inl (by rcases he with rfl | rfl | rfl | rfl <;> decide)),
       List.forall_mem_singleton.mpr (.inr (.inr (.inr (.inr hc))))⟩⟩
  | .tail_dot _ hs => List.forall_mem_append.mpr
      ⟨hs.chars, List.forall_mem_singleton.mpr (.inr (.inr (.inr (.inl rfl))))⟩

theorem CharacterConstant.split {w} :
    CharacterConstant w → ∃ p r, (∀ y ∈ p, y = 'L' ∨ y = 'u' ∨ y = 'U') ∧ w = p ++ '\'' :: r
  | .mk none .. => ⟨[], _, nofun, rfl⟩
  | .mk (some ⟨c, hc⟩) .. => ⟨[c], _, List.forall_mem_singleton.mpr hc, rfl⟩

theorem StringLiteral.split {w} :
    StringLiteral w → ∃ p r, (∀ y ∈ p, y = 'u' ∨ y = '8' ∨ y = 'U' ∨ y = 'L') ∧ w = p ++ '"' :: r
  | .mk none _ => ⟨[], _, nofun, rfl⟩
  | .mk (some ⟨_, h⟩) _ => by cases h <;> exact ⟨_, _, by simp, rfl⟩

/-- The characters punctuators start with: each is a punctuator by itself. -/
def punctuatorHeads : List Char := "[](){}.-+&*~!/%<>^|?:;=,#".toList

theorem Punctuator.head {c w} (h : Punctuator (c :: w)) : c ∈ punctuatorHeads :=
  (by decide : ∀ p ∈ punctuators.map String.toList, ∀ c ∈ p.head?, c ∈ punctuatorHeads) _ h c rfl

theorem Punctuator.single {c} (h : c ∈ punctuatorHeads) : Punctuator [c] :=
  (by decide : ∀ c ∈ punctuatorHeads, [c] ∈ punctuators.map String.toList) c h

/-! ## Where preprocessing tokens end

What a reader needs to know that a token ends: no preprocessing token goes on past a certain
character. These are the facts the fast path of phase 3 rests on. -/

namespace PreprocessingToken

variable {header : Bool}

theorem Identifier.append {u} :
    ∀ {w}, Identifier u → (∀ y ∈ w, Nondigit y ∨ Digit y) → Identifier (u ++ w)
  | [], hu, _ => Eq.subst (motive := Identifier) (List.append_nil u).symm hu
  | y :: w, hu, hw =>
    have hy : Identifier (u ++ [y]) := (hw y (.head _)).elim
      (fun h => .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)) (fun h => .tail_digit _ _ hu h)
    Eq.subst (motive := Identifier) (List.append_assoc u [y] w)
      (append hy fun z hz => hw z (.tail _ hz))

theorem PPNumber.append {u} :
    ∀ {w}, PPNumber u → (∀ y ∈ w, Nondigit y ∨ Digit y ∨ y = '.') → PPNumber (u ++ w)
  | [], hu, _ => Eq.subst (motive := PPNumber) (List.append_nil u).symm hu
  | y :: w, hu, hw =>
    have hy : PPNumber (u ++ [y]) := match hw y (.head _) with
      | .inl h => .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)
      | .inr (.inl h) => .tail_digit _ _ hu h
      | .inr (.inr h) => Eq.subst (motive := fun c => PPNumber (u ++ [c])) h.symm (.tail_dot _ hu)
    Eq.subst (motive := PPNumber) (List.append_assoc u [y] w)
      (append hy fun z hz => hw z (.tail _ hz))

/-- A word `v ++ e :: x`, all of `v` in `P`, and `e` neither in `P` nor `q`, is not `p ++ q :: r`
with all of `p` in `P`: the first `q` is not where it would have to be. -/
theorem split_absurd {P : Char → Prop} {v e x p q r} (hv : ∀ y ∈ v, P y) (he : ¬P e) (heq : e ≠ q)
    (hq : ¬P q) (hp : ∀ y ∈ p, P y) (h : v ++ e :: x = p ++ q :: r) : False :=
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
private theorem elim_cons {header a v} {P : Prop} (h : PreprocessingToken header (a :: v))
    (hh : a = '<' ∨ a = '"' → HeaderName (a :: v) → P)
    (hi : Nondigit a ∨ a = '\\' → Identifier (a :: v) → P)
    (hn : Digit a ∨ a = '.' → PPNumber (a :: v) → P)
    (hc : (a = 'L' ∨ a = 'u' ∨ a = 'U' ∨ a = '\'') → CharacterConstant (a :: v) → P)
    (hs : (a = 'u' ∨ a = 'U' ∨ a = 'L' ∨ a = '"') → StringLiteral (a :: v) → P)
    (hp : a ∈ punctuatorHeads → Punctuator (a :: v) → P)
    (ho : v = [] → ¬Punctuator [a] → P) : P := by
  generalize hu : a :: v = u at h
  cases h with
  | header_name _ _ h => subst hu; exact hh (HeaderName.head h) h
  | identifier _ h =>
    subst hu; exact hi (match h.head with
      | ⟨_, _, e, h'⟩ =>
        Eq.subst (motive := fun c => Nondigit c ∨ c = '\\') (List.cons.inj e).1.symm h') h
  | pp_number _ h => subst hu; exact hn (match h.head with
      | ⟨_, _, e, .inl h'⟩ => .inl (Eq.subst (motive := Digit) (List.cons.inj e).1.symm h')
      | ⟨_, _, e, .inr ⟨h', _⟩⟩ =>
        .inr (Eq.subst (motive := (· = '.')) (List.cons.inj e).1.symm h')) h
  | character_constant _ h =>
    subst hu; exact hc (match h.head with
      | ⟨_, _, e, h'⟩ => Eq.subst (motive := fun c => c = 'L' ∨ c = 'u' ∨ c = 'U' ∨ c = '\'')
          (List.cons.inj e).1.symm h') h
  | string_literal _ h =>
    subst hu; exact hs (match h.head with
      | ⟨_, _, e, h'⟩ => Eq.subst (motive := fun c => c = 'u' ∨ c = 'U' ∨ c = 'L' ∨ c = '"')
          (List.cons.inj e).1.symm h') h
  | punctuator _ h => subst hu; exact hp (Punctuator.head h) h
  | other _ _ _ _ _ _ _ np =>
    exact ho (List.cons.inj hu).2
      (Eq.subst (motive := fun c => ¬Punctuator [c]) (List.cons.inj hu).1.symm np)

/-- **An identifier ends** before a character that continues no identifier and is no quote (a quote
could make it an encoding prefix). -/
theorem identifier_stop {a w e x}
    (ha : Nondigit a ∧ ¬Digit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '.')
    (hw : ∀ y ∈ w, Nondigit y ∨ Digit y)
    (he : ¬Nondigit e ∧ ¬HexadecimalDigit e ∧ e ≠ '\\' ∧ e ≠ '\'' ∧ e ≠ '"') :
    ¬PreprocessingToken header (a :: w ++ e :: x) := fun h =>
  have hv : ∀ y ∈ a :: w, Nondigit y ∨ Digit y
    | _, .head _ => .inl ha.1
    | y, .tail _ hy => hw y hy
  have hne : ¬(Nondigit e ∨ Digit e) := fun h => h.elim he.1 fun hd => he.2.1 (.digit hd)
  elim_cons h (fun h _ => h.elim ha.2.2.2.1 ha.2.2.2.2.1)
    (fun _ hi => match hi.chars e (List.mem_cons_of_mem _ (List.mem_append_right _ (.head _))) with
      | .inl h => he.2.2.1 h | .inr (.inl h) => he.1 h | .inr (.inr h) => he.2.1 h)
    (fun h _ => h.elim ha.2.1 ha.2.2.2.2.2)
    (fun _ hc => match hc.split with
      | ⟨_, _, hp, e'⟩ => split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.1
          (by decide) (fun y hy => by rcases hp y hy with rfl | rfl | rfl <;> decide) e')
    (fun _ hs => match hs.split with
      | ⟨_, _, hp, e'⟩ => split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.2
          (by decide) (fun y hy => by rcases hp y hy with rfl | rfl | rfl | rfl <;> decide) e')
    (fun h _ => ha.2.2.1 h) (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-- **A preprocessing number ends** before a character that continues none: no letter, digit,
`_`, `.`, `\`, or sign. -/
theorem number_stop {a w e x}
    (ha : Digit a ∧ ¬Nondigit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧ a ≠ '\\' ∧
      a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (he : ¬(e = '\\' ∨ Nondigit e ∨ HexadecimalDigit e ∨ e = '.' ∨ e = '+' ∨ e = '-')) :
    ¬PreprocessingToken header (a :: w ++ e :: x) := fun h =>
  elim_cons h (fun h _ => h.elim ha.2.2.2.1 ha.2.2.2.2.1)
    (fun h _ => h.elim ha.2.1 ha.2.2.2.2.2.2.1)
    (fun _ hp => he (hp.chars e (List.mem_cons_of_mem _ (List.mem_append_right _ (.head _)))))
    (fun h _ => by simp_all) (fun h _ => by simp_all) (fun h _ => ha.2.2.1 h)
    (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-- A punctuator that no punctuator continues: `[ ] ( ) { } ~ , ;`. -/
theorem Punctuator.solo {c w} (hc : c ∈ "[](){}~,;".toList) (h : Punctuator (c :: w)) : w = [] :=
  List.length_eq_zero_iff.mp (Nat.succ.inj ((by decide : ∀ p ∈ punctuators.map String.toList,
    ∀ c ∈ p.head?, c ∈ "[](){}~,;".toList → p.length = 1) _ h c rfl hc))

/-- **From a punctuator's first character, only punctuators start** — but for `<`, `.` and `/`. -/
theorem punctuator_of {a v}
    (ha : a ∈ punctuatorHeads ∧ ¬Nondigit a ∧ ¬HexadecimalDigit a ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧
      a ≠ '.' ∧ a ≠ '\\' ∧ a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (h : PreprocessingToken header (a :: v)) : Punctuator (a :: v) :=
  elim_cons h (fun h _ => (h.elim ha.2.2.2.1 ha.2.2.2.2.1).elim)
    (fun h _ => (h.elim ha.2.1 ha.2.2.2.2.2.2.2.1).elim)
    (fun h _ => (h.elim (fun hd => ha.2.2.1 (.digit hd)) ha.2.2.2.2.2.2.1).elim)
    (fun h _ => by simp_all) (fun h _ => by simp_all) (fun _ hp => hp)
    (fun _ np => (np (Punctuator.single ha.1)).elim)

/-! ### Literals

A quote that ends a literal cannot sit inside a longer one: within the characters of a literal a
quote follows a backslash. -/

theorem Sequence.mem_single {p : Char → Prop} {s} : Plus (Single p) s → ∀ c ∈ s, p c
  | .single _ ⟨_, hc, rfl⟩, _, .head _ => hc
  | .tail _ _ h ⟨_, hc, rfl⟩, d, hd => (List.mem_append.mp hd).elim (mem_single h d)
      fun hd => Eq.subst (motive := p) (List.eq_of_mem_singleton hd).symm hc

private theorem HexadecimalEscapeSequence.head {w} :
    HexadecimalEscapeSequence w → ∃ r, w = '\\' :: r
  | .head .. => ⟨_, rfl⟩
  | .tail _ d h _ => match head h with | ⟨r, e⟩ => ⟨r ++ [d], by simp [e]⟩

/-- Every escape sequence starts with a backslash. -/
theorem EscapeSequence.head : ∀ {w}, EscapeSequence w → ∃ r, w = '\\' :: r
  | _, .simple _ ⟨_, _, rfl⟩ => ⟨[_], rfl⟩
  | _, .octal _ (.one ..) | _, .octal _ (.two ..) | _, .octal _ (.three ..)
  | _, .ucn _ (.u ..) | _, .ucn _ (.U ..) => ⟨_, rfl⟩
  | _, .hex _ h => HexadecimalEscapeSequence.head h

/-- Characters other than `q`, and escape sequences, one after another: there a `q` follows a
backslash, so it is not after characters none of which is a backslash. -/
theorem Star.quote_escaped {P : Char → Prop} {q : Char} (hq : ¬P q) (hb : q ≠ '\\') {z}
    (h : Star (fun u => Single P u ∨ EscapeSequence u) z) :
    ∀ w y, z = w ++ q :: y → (∀ c ∈ w, c ≠ '\\') → False := by
  induction h with
  | nil => intro w y e; cases w <;> cases e
  | cons _ _ hu _ ih =>
    intro w y e hw
    rcases List.append_eq_append_iff.mp e with ⟨a, e₁, e₂⟩ | ⟨_ | ⟨d, b⟩, e₁, e₂⟩
    · exact ih a y e₂ fun c hc =>
        hw c (Eq.subst (motive := (c ∈ ·)) e₁.symm (List.mem_append_right _ hc))
    · simp only [List.append_nil, List.nil_append] at e₁ e₂; exact ih [] y e₂.symm nofun
    · obtain ⟨rfl, -⟩ := List.cons.inj e₂
      rcases hu with ⟨c, hc, e'⟩ | he
      · cases w with
        | nil => exact hq (Eq.subst (motive := P) (List.cons.inj (e'.symm.trans e₁)).1 hc)
        | cons _ _ => simp [e'] at e₁
      · obtain ⟨r, e'⟩ := EscapeSequence.head he
        cases w with
        | nil => exact hb (List.cons.inj (e'.symm.trans e₁)).1.symm
        | cons v _ => exact hw v (.head _) (List.cons.inj (e'.symm.trans e₁)).1.symm

/-- Characters of `P` alone are words of `Star (Single P ∨ L)`, one character each. -/
theorem Star.of_chars {P : Char → Prop} {L : List Char → Prop} {w} (h : ∀ c ∈ w, P c) :
    Star (fun u => Single P u ∨ L u) w :=
  match w with
  | [] => .nil
  | c :: w => .cons [c] w (.inl ⟨c, h c (.head w), rfl⟩) (of_chars fun d hd => h d (hd.tail c))

/-- The quote that ends `s` and then `q`: if `s ++ [q]` is `w ++ q :: c :: x`, that `q` is in
`s`. -/
theorem split_quote {s w x : List Char} {q c} (e : s ++ [q] = w ++ q :: c :: x) :
    ∃ b, s = w ++ q :: b :=
  match List.append_eq_append_iff.mp e with
  | .inl ⟨_, _, e₂⟩ => by have := congrArg List.length e₂; simp at this; omega
  | .inr ⟨[], _, e₂⟩ => nomatch (List.cons.inj e₂).2
  | .inr ⟨_ :: b, e₁, e₂⟩ =>
    ⟨b, Eq.subst (motive := fun d => s = w ++ d :: b) (List.cons.inj e₂).1.symm e₁⟩

/-- A string literal of characters that need no escape. -/
theorem StringLiteral.of_chars {w} (hw : ∀ c ∈ w, c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') :
    StringLiteral ('"' :: (w ++ ['"'])) :=
  match w with
  | [] => .mk none none
  | c :: w => .mk none (some ⟨c :: w,
      (Plus.iff_star' fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
        fun h => match EscapeSequence.head h with | ⟨_, e⟩ => nomatch e).mpr
        ⟨Star.of_chars hw, nofun⟩⟩)

/-- A character constant of characters that need no escape, at least one. -/
theorem CharacterConstant.of_chars {w} (hw : ∀ c ∈ w, c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n')
    (hn : w ≠ []) : CharacterConstant ('\'' :: (w ++ ['\''])) :=
  .mk none w <| (Plus.iff_star' fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
    fun h => match EscapeSequence.head h with | ⟨_, e⟩ => nomatch e).mpr ⟨Star.of_chars hw, hn⟩

/-- **A string literal ends at its closing quote**, when no backslash comes before it: no
preprocessing token goes on past it, header names included. -/
theorem string_stop {header : Bool} {w c x} (hw : ∀ y ∈ w, y ≠ '"' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('"' :: (w ++ ['"']) ++ c :: x) := fun h =>
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  have e : ∀ {s : List Char}, '"' :: (s ++ ['"']) = '"' :: (w ++ ['"']) ++ c :: x →
      ∃ b, s = w ++ '"' :: b := fun e' => split_quote (by simpa using e')
  elim_cons h
    (fun _ hn => (fun (u : List Char) (hu : u = '"' :: (w ++ ['"']) ++ c :: x)
        (hn : HeaderName u) =>
      match hn, hu with
      | .angle .., hu => by simp at hu
      | .quote s hs, hu =>
        match e hu with | ⟨_, es⟩ => (Sequence.mem_single hs '"' (by simp [es])).2 rfl) _ rfl hn)
    (fun h _ => by rcases h with h | h <;> exact absurd h (by decide))
    (fun h _ => by rcases h with h | h <;> exact absurd h (by decide))
    (fun h _ => by simp at h)
    (fun _ hs => (fun (u : List Char) (hu : u = '"' :: (w ++ ['"']) ++ c :: x)
        (hs : StringLiteral u) =>
      match hs, hu with
      | .mk none none, hu => by obtain ⟨_, e'⟩ := e hu; simp at e'
      | .mk none (some ⟨_, hs⟩), hu => match e hu, Plus.iff_star.mp hs with
        | ⟨_, es⟩, ⟨u₁, v₁, hu₁, hv₁, e₁⟩ =>
          Star.quote_escaped (P := fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
            (.cons u₁ v₁ hu₁ hv₁) w _ (e₁.symm.trans es) hb
      | .mk (some ⟨_, hp⟩) _, hu => by cases hp <;> simp at hu) _ rfl hs)
    (fun h _ => absurd h (by decide)) (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-- **A character constant ends at its closing quote**, when no backslash comes before it. -/
theorem char_stop {header : Bool} {w c x} (hw : ∀ y ∈ w, y ≠ '\'' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('\'' :: (w ++ ['\'']) ++ c :: x) := fun h =>
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  elim_cons h
    (fun h _ => by simp at h)
    (fun h _ => by rcases h with h | h <;> exact absurd h (by decide))
    (fun h _ => by rcases h with h | h <;> exact absurd h (by decide))
    (fun _ hc => (fun (u : List Char) (hu : u = '\'' :: (w ++ ['\'']) ++ c :: x)
        (hc : CharacterConstant u) =>
      match hc, hu with
      | .mk none s hs, hu =>
        match split_quote (s := s) (q := '\'') (c := c) (x := x) (by simpa using hu),
          Plus.iff_star.mp hs with
        | ⟨_, es⟩, ⟨u₁, v₁, hu₁, hv₁, e₁⟩ =>
          Star.quote_escaped (P := fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
            (.cons u₁ v₁ hu₁ hv₁) w _ (e₁.symm.trans es) hb
      | .mk (some ⟨_, hp⟩) _ _, hu => by rcases hp with rfl | rfl | rfl <;> simp at hu) _ rfl hc)
    (fun h _ => by simp at h) (fun h _ => absurd h (by decide))
    (fun h _ => nomatch (List.append_eq_nil_iff.mp h).2)

/-! ### Punctuators the fast path reads by their first bytes -/

/-- **A `.` alone is a punctuator** when neither a digit nor another `.` follows it: no number
starts there (`. digit`), and the only longer punctuator from `.` is `...`. -/
theorem dot_stop {d x} (hd : ¬Digit d) (hne : d ≠ '.') :
    ¬PreprocessingToken header ('.' :: d :: x) := fun h =>
  elim_cons h (fun h _ => by simp at h)
    (fun h _ => by rcases h with h | h <;> exact absurd h (by decide))
    (fun _ hn => match hn.head with
      | ⟨_, _, e, .inl h⟩ => absurd (Eq.subst (motive := Digit) (List.cons.inj e).1.symm h)
          (by decide)
      | ⟨_, _, e, .inr ⟨_, _, _, e', h⟩⟩ =>
        hd (Eq.subst (motive := Digit) (List.cons.inj ((List.cons.inj e).2.trans e')).1.symm h))
    (fun h _ => by simp at h) (fun h _ => by simp at h)
    (fun _ hp => hne ((by decide : ∀ p ∈ punctuators.map String.toList,
      p[0]? = some '.' → ∀ c, p[1]? = some c → c = '.') _ hp rfl d rfl))
    (fun h _ => nomatch h)

/-- Where header names are not recognized, a token that starts with `<` is a punctuator. -/
theorem lt_punctuator {v} (h : PreprocessingToken false ('<' :: v)) : Punctuator ('<' :: v) := by
  generalize hu : '<' :: v = u at h
  cases h with
  | header_name _ hf => cases hf
  | identifier _ h =>
    obtain ⟨_, _, e, h'⟩ := h.head; subst hu; exact absurd
      (Eq.subst (motive := fun c => Nondigit c ∨ c = '\\') (List.cons.inj e).1.symm h') (by decide)
  | pp_number _ h =>
    obtain ⟨_, _, e, h'⟩ := h.head; subst hu
    rcases h' with h' | ⟨h', _⟩
    · exact absurd (Eq.subst (motive := Digit) (List.cons.inj e).1.symm h') (by decide)
    · exact absurd (Eq.subst (motive := (· = '.')) (List.cons.inj e).1.symm h') (by decide)
  | character_constant _ h =>
    obtain ⟨_, _, e, h'⟩ := h.head; subst hu; exact absurd
      (Eq.subst (motive := fun c => c = 'L' ∨ c = 'u' ∨ c = 'U' ∨ c = '\'')
        (List.cons.inj e).1.symm h') (by decide)
  | string_literal _ h =>
    obtain ⟨_, _, e, h'⟩ := h.head; subst hu; exact absurd
      (Eq.subst (motive := fun c => c = 'u' ∨ c = 'U' ∨ c = 'L' ∨ c = '"')
        (List.cons.inj e).1.symm h') (by decide)
  | punctuator _ h => subst hu; exact h
  | other _ _ _ _ _ _ _ np =>
    exact (np (Eq.subst (motive := fun c => Punctuator [c]) (List.cons.inj hu).1
      (Punctuator.single (by decide)))).elim

end PreprocessingToken
