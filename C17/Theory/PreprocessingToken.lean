module

public import C17.Decidable.PreprocessingToken
public import C17.Theory.Grammar
public import C17.Theory.List

@[expose] public section

/-! ## What words start and continue with

Which characters each kind of preprocessing token starts with, and which an identifier or a
preprocessing number can hold: what a reader needs to know where a token must end. -/

theorem HeaderName.head {c w} : HeaderName (c :: w) → c = '<' ∨ c = '"'
  | .angle .. => .inl rfl
  | .quote .. => .inr rfl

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

theorem Identifier.chars {w} : Identifier w → ∀ y ∈ w, y = '\\' ∨ Nondigit y ∨ HexadecimalDigit y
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
  | .mk (some ⟨_, .inl rfl⟩) _ | .mk (some ⟨_, .inr (.inl rfl)⟩) _
  | .mk (some ⟨_, .inr (.inr (.inl rfl))⟩) _ | .mk (some ⟨_, .inr (.inr (.inr rfl))⟩) _ =>
    ⟨_, _, rfl, by simp⟩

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
  | .tail_nondigit _ _ hs h => List.forall_mem_append.mpr ⟨hs.chars, fun y hy =>
      (h.chars y hy).imp_right (·.imp_right .inl)⟩
  | .tail_sign _ e _ hs he hc => List.forall_mem_append.mpr ⟨hs.chars, List.forall_mem_cons.mpr
      ⟨.inr (.inl (match e, he with
        | _, .inl rfl | _, .inr (.inl rfl) | _, .inr (.inr (.inl rfl)) | _, .inr (.inr (.inr rfl)) =>
          by decide)),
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
  | .mk (some ⟨_, .inl rfl⟩) _ | .mk (some ⟨_, .inr (.inl rfl)⟩) _
  | .mk (some ⟨_, .inr (.inr (.inl rfl))⟩) _ | .mk (some ⟨_, .inr (.inr (.inr rfl))⟩) _ =>
    ⟨_, _, by simp, rfl⟩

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

theorem Identifier.append {u w} (hu : Identifier u) (hw : ∀ y ∈ w, Nondigit y ∨ Digit y) :
    Identifier (u ++ w) := by
  induction w generalizing u with
  | nil => simpa using hu
  | cons y w ih =>
    have hy : Identifier (u ++ [y]) := (hw y (.head _)).elim
      (fun h => .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)) (fun h => .tail_digit _ _ hu h)
    simpa using ih hy fun z hz => hw z (.tail _ hz)

theorem PPNumber.append {u w} (hu : PPNumber u) (hw : ∀ y ∈ w, Nondigit y ∨ Digit y ∨ y = '.') :
    PPNumber (u ++ w) := by
  induction w generalizing u with
  | nil => simpa using hu
  | cons y w ih =>
    have hy : PPNumber (u ++ [y]) := by
      rcases hw y (.head _) with h | h | rfl
      · exact .tail_nondigit _ _ hu (.inl ⟨y, h, rfl⟩)
      · exact .tail_digit _ _ hu h
      · exact .tail_dot _ hu
    simpa using ih hy fun z hz => hw z (.tail _ hz)

/-- A word `v ++ e :: x`, all of `v` in `P`, and `e` neither in `P` nor `q`, is not `p ++ q :: r`
with all of `p` in `P`: the first `q` is not where it would have to be. -/
theorem split_absurd {P : Char → Prop} {v e x p q r} (hv : ∀ y ∈ v, P y) (he : ¬P e) (heq : e ≠ q)
    (hq : ¬P q) (hp : ∀ y ∈ p, P y) (h : v ++ e :: x = p ++ q :: r) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨_ | ⟨y, a⟩, e₁, e₂⟩ | ⟨_ | ⟨y, b⟩, e₁, e₂⟩
  · exact heq (List.cons.inj e₂).1
  · obtain ⟨rfl, -⟩ := List.cons.inj e₂
    exact he (hp _ (e₁ ▸ List.mem_append_right _ (.head _)))
  · exact heq (List.cons.inj e₂).1.symm
  · obtain ⟨rfl, -⟩ := List.cons.inj e₂
    exact hq (hv _ (e₁ ▸ List.mem_append_right _ (.head _)))

/-- **An identifier ends** before a character that continues no identifier and is no quote (a quote
could make it an encoding prefix). -/
theorem identifier_stop {a w e x}
    (ha : Nondigit a ∧ ¬Digit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '.')
    (hw : ∀ y ∈ w, Nondigit y ∨ Digit y)
    (he : ¬Nondigit e ∧ ¬HexadecimalDigit e ∧ e ≠ '\\' ∧ e ≠ '\'' ∧ e ≠ '"') :
    ¬PreprocessingToken header (a :: w ++ e :: x) := by
  have hv : ∀ y ∈ a :: w, Nondigit y ∨ Digit y
    | _, .head _ => .inl ha.1
    | y, .tail _ hy => hw y hy
  have hne : ¬(Nondigit e ∨ Digit e) := fun h => h.elim he.1 fun hd => he.2.1 (.digit hd)
  intro h
  generalize hu : a :: w ++ e :: x = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h
                          · exact ha.2.2.2.1 h
                          · exact ha.2.2.2.2.1 h
  | identifier _ hi =>
    rcases hi.chars e (hu ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (.head _))) with h | h | h
    · exact he.2.2.1 h
    · exact he.1 h
    · exact he.2.1 h
  | pp_number _ hp =>
    obtain ⟨c, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨rfl, -⟩
    · exact ha.2.1 h
    · exact ha.2.2.2.2.2 rfl
  | character_constant _ hc =>
    obtain ⟨p, r, hp, e'⟩ := hc.split
    exact split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.1 (by decide)
      (fun y hy => by rcases hp y hy with rfl | rfl | rfl <;> decide) (hu.trans e')
  | string_literal _ hs =>
    obtain ⟨p, r, hp, e'⟩ := hs.split
    exact split_absurd (P := fun y => Nondigit y ∨ Digit y) hv hne he.2.2.2.2 (by decide)
      (fun y hy => by rcases hp y hy with rfl | rfl | rfl | rfl <;> decide) (hu.trans e')
  | punctuator _ hp => subst hu; exact ha.2.2.1 (Punctuator.head hp)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

/-- **A preprocessing number ends** before a character that continues none: no letter, digit,
`_`, `.`, `\`, or sign. -/
theorem number_stop {a w e x}
    (ha : Digit a ∧ ¬Nondigit a ∧ a ∉ punctuatorHeads ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧ a ≠ '\\' ∧
      a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (he : ¬(e = '\\' ∨ Nondigit e ∨ HexadecimalDigit e ∨ e = '.' ∨ e = '+' ∨ e = '-')) :
    ¬PreprocessingToken header (a :: w ++ e :: x) := by
  intro h
  generalize hu : a :: w ++ e :: x = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h
                          · exact ha.2.2.2.1 h
                          · exact ha.2.2.2.2.1 h
  | identifier _ hi =>
    obtain ⟨c, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h
    · exact ha.2.1 h
    · exact ha.2.2.2.2.2.2.1 h
  | pp_number _ hp => exact he (hp.chars e (hu ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (.head _))))
  | character_constant _ hc =>
    obtain ⟨c, v, e', h⟩ := hc.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact ha.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.2.2.2.2.2 h
    · exact ha.2.2.2.2.2.1 h
  | string_literal _ hs =>
    obtain ⟨c, v, e', h⟩ := hs.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact ha.2.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.2.2.2.2.2 h
    · exact ha.2.2.2.2.2.2.2.1 h
    · exact ha.2.2.2.2.1 h
  | punctuator _ hp => subst hu; exact ha.2.2.1 (Punctuator.head hp)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

theorem Punctuator.solo {c w} (hc : c ∈ "[](){}~,;".toList) (h : Punctuator (c :: w)) : w = [] := by
  have := (by decide : ∀ p ∈ punctuators.map String.toList, ∀ c ∈ p.head?,
    c ∈ "[](){}~,;".toList → p.length = 1) _ h c rfl hc
  simpa using this

/-- **From a punctuator's first character, only punctuators start** — but for `<`, `.` and `/`. -/
theorem punctuator_of {a v}
    (ha : a ∈ punctuatorHeads ∧ ¬Nondigit a ∧ ¬HexadecimalDigit a ∧ a ≠ '<' ∧ a ≠ '"' ∧ a ≠ '\'' ∧
      a ≠ '.' ∧ a ≠ '\\' ∧ a ≠ 'L' ∧ a ≠ 'u' ∧ a ≠ 'U')
    (h : PreprocessingToken header (a :: v)) : Punctuator (a :: v) := by
  generalize hu : a :: v = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h
                          · exact (ha.2.2.2.1 h).elim
                          · exact (ha.2.2.2.2.1 h).elim
  | identifier _ hi =>
    obtain ⟨c, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h
    · exact (ha.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.1 h).elim
  | pp_number _ hp =>
    obtain ⟨c, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨h, -⟩
    · exact (ha.2.2.1 (.digit h)).elim
    · exact (ha.2.2.2.2.2.2.1 h).elim
  | character_constant _ hc =>
    obtain ⟨c, v, e', h⟩ := hc.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact (ha.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.2.2 h).elim
    · exact (ha.2.2.2.2.2.1 h).elim
  | string_literal _ hs =>
    obtain ⟨c, v, e', h⟩ := hs.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h
    · exact (ha.2.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.2.2 h).elim
    · exact (ha.2.2.2.2.2.2.2.2.1 h).elim
    · exact (ha.2.2.2.2.1 h).elim
  | punctuator _ hp => exact hu ▸ hp
  | other c _ _ _ _ _ _ hp =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu
    exact (hp (Punctuator.single ha.1)).elim

/-! ### Literals

A quote that ends a literal cannot sit inside a longer one: within the characters of a literal a
quote follows a backslash. -/

theorem Sequence.mem_single {p : Char → Prop} {s} (h : Plus (Single p) s) : ∀ c ∈ s, p c := by
  induction h with
  | single w h => obtain ⟨c, hc, rfl⟩ := h; simpa using hc
  | tail s w _ h ih =>
    obtain ⟨c, hc, rfl⟩ := h
    simp only [List.mem_append, List.mem_singleton]
    rintro d (hd | rfl)
    · exact ih d hd
    · exact hc

theorem EscapeSequence.head {w} (h : EscapeSequence w) : ∃ r, w = '\\' :: r := by
  rcases h with ⟨c, -, rfl⟩ | h | h | h
  · exact ⟨_, rfl⟩
  · cases h <;> exact ⟨_, rfl⟩
  · induction h with
    | head => exact ⟨_, rfl⟩
    | tail s d _ _ ih => obtain ⟨r, rfl⟩ := ih; exact ⟨_, rfl⟩
  · cases h <;> exact ⟨_, rfl⟩

/-- Characters other than `q`, and escape sequences, one after another: there a `q` follows a
backslash, so it is not after characters none of which is a backslash. -/
theorem Star.quote_escaped {P : Char → Prop} {q : Char} (hq : ¬P q) (hb : q ≠ '\\') {z}
    (h : Star (fun u => Single P u ∨ EscapeSequence u) z) :
    ∀ w y, z = w ++ q :: y → (∀ c ∈ w, c ≠ '\\') → False := by
  induction h with
  | nil => intro w y e; simp at e
  | cons _ _ hu _ ih =>
    intro w y e hw
    rcases List.append_eq_append_iff.mp e with ⟨a, e₁, e₂⟩ | ⟨_ | ⟨d, b⟩, e₁, e₂⟩
    · exact ih a y e₂ fun c hc => hw c (e₁ ▸ List.mem_append_right _ hc)
    · simp only [List.append_nil, List.nil_append] at e₁ e₂
      exact ih [] y e₂.symm nofun
    · obtain ⟨rfl, -⟩ := List.cons.inj e₂
      rcases hu with ⟨c, hc, e'⟩ | he
      · rw [e'] at e₁
        cases w with
        | nil => obtain ⟨rfl, -⟩ := List.cons.inj e₁; exact hq hc
        | cons => simp at e₁
      · obtain ⟨r, e'⟩ := EscapeSequence.head he
        rw [e'] at e₁
        cases w with
        | nil => exact hb (List.cons.inj e₁).1.symm
        | cons v w => exact hw v (.head _) (List.cons.inj e₁).1.symm

theorem Star.of_chars {P : Char → Prop} {L : List Char → Prop} {w} (h : ∀ c ∈ w, P c) :
    Star (fun u => Single P u ∨ L u) w :=
  match w with
  | [] => .nil
  | c :: w => .cons [c] w (.inl ⟨c, h c (.head w), rfl⟩) (of_chars fun d hd => h d (hd.tail c))


/-- The quote that ends `s` and then `q`: if `s ++ [q]` is `w ++ q :: c :: x`, that `q` is in `s`. -/
theorem split_quote {s w x : List Char} {q c} (e : s ++ [q] = w ++ q :: c :: x) :
    ∃ b, s = w ++ q :: b := by
  rcases List.append_eq_append_iff.mp e with ⟨a, -, e₂⟩ | ⟨_ | ⟨d, b⟩, e₁, e₂⟩
  · have := congrArg List.length e₂; simp at this; omega
  · simp at e₂
  · obtain ⟨rfl, -⟩ := List.cons.inj e₂; exact ⟨b, e₁⟩

theorem StringLiteral.of_chars {w} (hw : ∀ c ∈ w, c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') :
    StringLiteral ('"' :: (w ++ ['"'])) := by
  cases w with
  | nil => exact .mk none none
  | cons c w =>
    have : Plus SChar (c :: w) :=
      (Plus.iff_star' fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
        fun h => match EscapeSequence.head h with | ⟨_, e⟩ => nomatch e).mpr ⟨Star.of_chars hw, nofun⟩
    exact .mk none (some ⟨_, this⟩)

theorem CharacterConstant.of_chars {w} (hw : ∀ c ∈ w, c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n')
    (hn : w ≠ []) : CharacterConstant ('\'' :: (w ++ ['\''])) :=
  .mk none w <| (Plus.iff_star' fun h => h.elim (fun ⟨_, _, e⟩ => nomatch e)
    fun h => match EscapeSequence.head h with | ⟨_, e⟩ => nomatch e).mpr ⟨Star.of_chars hw, hn⟩

/-- **A string literal ends at its closing quote**, when no backslash comes before it: no
preprocessing token goes on past it, header names included. -/
theorem string_stop {header : Bool} {w c x} (hw : ∀ y ∈ w, y ≠ '"' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('"' :: (w ++ ['"']) ++ c :: x) := by
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  intro h
  generalize hu : '"' :: (w ++ ['"']) ++ c :: x = u at h
  have e : ∀ {s : List Char}, '"' :: (s ++ ['"']) = u → ∃ b, s = w ++ '"' :: b := by
    intro s e'
    rw [← hu] at e'
    exact split_quote (by simpa using e')
  cases h with
  | header_name _ _ hn =>
    cases hn with
    | angle => simp at hu
    | quote s hs =>
      obtain ⟨b, rfl⟩ := e rfl
      exact (Sequence.mem_single hs '"' (by simp)).2 rfl
  | identifier _ hi =>
    obtain ⟨d, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  | pp_number _ hp =>
    obtain ⟨d, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  | character_constant _ hc =>
    obtain ⟨d, v, e', h⟩ := hc.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h <;> exact absurd h (by decide)
  | string_literal _ hs =>
    obtain ⟨p, s⟩ := hs
    rcases p with _ | ⟨p, hp⟩
    · rcases s with _ | ⟨s, hs⟩
      · obtain ⟨b, e'⟩ := e (s := []) rfl
        simp at e'
      · obtain ⟨b, rfl⟩ := e rfl
        obtain ⟨u₁, v₁, hu₁, hv₁, e₁⟩ := Plus.iff_star.mp hs
        exact Star.quote_escaped (P := fun c => c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
          (.cons u₁ v₁ hu₁ hv₁) w b e₁.symm hb
    · rcases hp with rfl | rfl | rfl | rfl <;> simp at hu
  | punctuator _ hp =>
    subst hu
    exact absurd (Punctuator.head hp) (by decide)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

/-- **A character constant ends at its closing quote**, when no backslash comes before it. -/
theorem char_stop {header : Bool} {w c x} (hw : ∀ y ∈ w, y ≠ '\'' ∧ y ≠ '\\' ∧ y ≠ '\n') :
    ¬PreprocessingToken header ('\'' :: (w ++ ['\'']) ++ c :: x) := by
  have hb : ∀ y ∈ w, y ≠ '\\' := fun y hy => (hw y hy).2.1
  intro h
  generalize hu : '\'' :: (w ++ ['\'']) ++ c :: x = u at h
  cases h with
  | header_name _ _ hn => subst hu; rcases HeaderName.head hn with h | h <;> exact absurd h (by decide)
  | identifier _ hi =>
    obtain ⟨d, v, e', h⟩ := hi.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h <;> exact absurd h (by decide)
  | pp_number _ hp =>
    obtain ⟨d, v, e', h⟩ := hp.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | ⟨h, -⟩ <;> exact absurd h (by decide)
  | character_constant _ hc =>
    obtain ⟨p, s, hs⟩ := hc
    rcases p with _ | ⟨p, hp⟩
    · obtain ⟨b, rfl⟩ : ∃ b, s = w ++ '\'' :: b := by
        apply split_quote (c := c) (x := x)
        simp at hu
        simpa using hu.symm
      obtain ⟨u₁, v₁, hu₁, hv₁, e₁⟩ := Plus.iff_star.mp hs
      exact Star.quote_escaped (P := fun c => c ≠ '\'' ∧ c ≠ '\\' ∧ c ≠ '\n') (by simp) (by decide)
        (.cons u₁ v₁ hu₁ hv₁) w b e₁.symm hb
    · rcases hp with rfl | rfl | rfl <;> simp at hu
  | string_literal _ hs =>
    obtain ⟨d, v, e', h⟩ := hs.head
    obtain ⟨rfl, -⟩ := List.cons.inj (hu.trans e')
    rcases h with h | h | h | h <;> exact absurd h (by decide)
  | punctuator _ hp =>
    subst hu
    exact absurd (Punctuator.head hp) (by decide)
  | other c _ _ _ _ _ _ _ => have := congrArg List.length hu; simp at this

end PreprocessingToken
