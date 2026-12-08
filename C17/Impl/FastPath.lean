import C17.Impl.Phases

/-! # The fast path: phase 3 over plain bytes

Most bytes of a C source file are *plain*: ASCII, but neither `?`, which may start a trigraph
sequence, nor `\`, which may start a line splice or a universal character name. Over a plain byte
the stream of phases 1 and 2 (`Phase2`) yields the byte as a character and moves one byte on
(`Phase2.next?_plain`): no decoding, no lookahead. So white space, identifiers, preprocessing
numbers and punctuators of plain bytes can be read a byte at a time, when the byte after them is
plain too, or the end.

Each fast reader returns a `Lexeme` with its own proof that it is the longest, and falls back to the
verified lexers wherever its condition fails. Lexemes are unique (`Lexeme` is a `Subsingleton`), so
the fast readers *equal* the verified ones on every input, and `@[csimp]` has compiled code use
them: `Phase2.space` and `Phase2.element?` are the specification, `Phase2.spaceFast` and
`Phase2.elementFast?` what runs. The common case is fast by proof, and the worst case is the
verified lexers, by the same proof. -/

open FiniteStream Lexer Comment

/-! ## Plain bytes -/

namespace Plain

/-- ASCII, not `?`, not `\`. -/
@[inline] def isPlain (b : UInt8) : Bool := b < 0x80 && b != 0x3F && b != 0x5C

/-- Space, horizontal tab, new-line, vertical tab, form feed. -/
@[inline] def isSpace (b : UInt8) : Bool := b == 0x20 || b - 9 < 4

/-- A letter or `_`. -/
@[inline] def isNondigit (b : UInt8) : Bool := (b ||| 0x20) - 0x61 < 26 || b == 0x5F

@[inline] def isDigit (b : UInt8) : Bool := b - 0x30 < 10

/-- What continues an identifier of plain bytes. -/
@[inline] def isIdent (b : UInt8) : Bool := isNondigit b || isDigit b

/-- What continues a preprocessing number of plain bytes, but for a sign. -/
@[inline] def isNumber (b : UInt8) : Bool := isIdent b || b == 0x2E

/-- A quote. -/
@[inline] def isQuote (b : UInt8) : Bool := b == 0x27 || b == 0x22

/-- A punctuator's first byte, from which only punctuators start: not `.` (which may start a
number), not `<` (which may start a header name), not `/` (which may start a comment), not `?`. -/
@[inline] def isPunct (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x2D | 0x2B | 0x26 | 0x2A | 0x7E | 0x21 | 0x25
  | 0x3E | 0x5E | 0x7C | 0x3A | 0x3B | 0x3D | 0x2C | 0x23 => true
  | _ => false

/-- A punctuator that no punctuator continues: `[ ] ( ) { } ~ , ;`. -/
@[inline] def isSolo (b : UInt8) : Bool :=
  match b with
  | 0x5B | 0x5D | 0x28 | 0x29 | 0x7B | 0x7D | 0x7E | 0x2C | 0x3B => true
  | _ => false

/-- A character of a string literal that needs no escape, and is plain: not `"`, not new-line. -/
@[inline] def isSChar (b : UInt8) : Bool := isPlain b && b != 0x22 && b != 0x0A

/-- A character of a character constant that needs no escape, and is plain: not `'`, not
new-line. -/
@[inline] def isCChar (b : UInt8) : Bool := isPlain b && b != 0x27 && b != 0x0A

/-- Facts of each byte, checked for all 256. -/
theorem all (P : UInt8 → Prop) [DecidablePred P] (h : ∀ n : Fin 256, P (UInt8.ofNat n)) (b : UInt8) :
    P b := by
  have := h ⟨b.toNat, b.toNat_lt⟩
  simpa using this

theorem plain_of_space : ∀ b, isSpace b → isPlain b := all _ (by decide +kernel)
theorem plain_of_ident : ∀ b, isIdent b → isPlain b := all _ (by decide +kernel)
theorem plain_of_number : ∀ b, isNumber b → isPlain b := all _ (by decide +kernel)
theorem plain_of_punct : ∀ b, isPunct b → isPlain b := all _ (by decide +kernel)

theorem lt_of_plain : ∀ b, isPlain b → b < 0x80 := all _ (by decide +kernel)
theorem plain_ne : ∀ b, isPlain b → Char.ofUInt8 b ≠ '?' ∧ Char.ofUInt8 b ≠ '\\' := all _ (by decide +kernel)

theorem space_iff : ∀ b, isPlain b → (isSpace b ↔ WhiteSpace (Char.ofUInt8 b)) := all _ (by decide +kernel)

/-- Each byte that continues an identifier is a letter, `_` or digit. -/
theorem ident : ∀ b, isIdent b → Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b) := all _ (by decide +kernel)

/-- A plain byte that continues no identifier, and is no quote, is no character that could. -/
theorem not_ident : ∀ b, isPlain b → !isIdent b → !isQuote b →
    ¬Nondigit (Char.ofUInt8 b) ∧ ¬HexadecimalDigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '\\' ∧
      Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"' := all _ (by decide +kernel)

theorem number : ∀ b, isNumber b → Nondigit (Char.ofUInt8 b) ∨ Digit (Char.ofUInt8 b) ∨
    Char.ofUInt8 b = '.' := all _ (by decide +kernel)

theorem not_number : ∀ b, isPlain b → !isNumber b → b != 0x2B → b != 0x2D →
    ¬(Char.ofUInt8 b = '\\' ∨ Nondigit (Char.ofUInt8 b) ∨ HexadecimalDigit (Char.ofUInt8 b) ∨
      Char.ofUInt8 b = '.' ∨ Char.ofUInt8 b = '+' ∨ Char.ofUInt8 b = '-') := all _ (by decide +kernel)

/-- What starts an identifier starts no other kind of preprocessing token (what
`identifier_stop` needs), nor a comment or quote (what `element?_of_ppToken` needs). -/
theorem nondigit : ∀ b, isNondigit b →
    (Nondigit (Char.ofUInt8 b) ∧ ¬Digit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ∉ punctuatorHeads ∧
      Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '.') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') := all _ (by decide +kernel)

/-- What starts a number starts no other kind of preprocessing token (`number_stop`), nor a comment
or quote. -/
theorem digit : ∀ b, isDigit b →
    (Digit (Char.ofUInt8 b) ∧ ¬Nondigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ∉ punctuatorHeads ∧
      Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '\\' ∧
      Char.ofUInt8 b ≠ 'L' ∧ Char.ofUInt8 b ≠ 'u' ∧ Char.ofUInt8 b ≠ 'U') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') := all _ (by decide +kernel)

/-- What starts a punctuator here starts no other kind of preprocessing token (`punctuator_of`),
nor a comment or quote. -/
theorem punct : ∀ b, isPunct b →
    (Char.ofUInt8 b ∈ punctuatorHeads ∧ ¬Nondigit (Char.ofUInt8 b) ∧
      ¬HexadecimalDigit (Char.ofUInt8 b) ∧ Char.ofUInt8 b ≠ '<' ∧ Char.ofUInt8 b ≠ '"' ∧
      Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '.' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ 'L' ∧
      Char.ofUInt8 b ≠ 'u' ∧ Char.ofUInt8 b ≠ 'U') ∧
    (Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '"') := all _ (by decide +kernel)

theorem solo : ∀ b, isSolo b → isPunct b ∧ Char.ofUInt8 b ∈ "[](){}~,;".toList :=
  all _ (by decide +kernel)

theorem schar : ∀ b, isSChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '"' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') := all _ (by decide +kernel)
theorem cchar : ∀ b, isCChar b → isPlain b ∧
    (Char.ofUInt8 b ≠ '\'' ∧ Char.ofUInt8 b ≠ '\\' ∧ Char.ofUInt8 b ≠ '\n') := all _ (by decide +kernel)

end Plain

/-! ## Phases 1 and 2 over plain bytes -/

namespace Phase2

variable {s : Utf8.Source}

/-- The stream at a cursor. -/
abbrev ofCursor (c : Utf8.Cursor s) : Phase2 s := ⟨⟨c⟩⟩

/-- The byte at the cursor. -/
abbrev byte (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) : UInt8 := s.bytes[c.pos.toNat]

/-- **Over a plain byte, phases 1 and 2 yield the byte and move one byte on.** -/
theorem next?_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) :
    next? (ofCursor c) = some (Char.ofUInt8 (byte c h), ofCursor (c.ascii h (Plain.lt_of_plain _ hb))) := by
  have e := c.next?_ascii h (Plain.lt_of_plain _ hb)
  have ⟨hq, hs⟩ := Plain.plain_ne _ hb
  show Splices.next? _ = _
  simp only [Splices.next?, Std.Stream.next?, Trigraphs.next?, e, hq, hs, ite_false]

theorem toList_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) :
    toList (ofCursor c) = Char.ofUInt8 (byte c h) :: toList (ofCursor (c.ascii h (Plain.lt_of_plain _ hb))) := by
  rw [toList_eq (ofCursor c), next?_plain c h hb]

theorem drop_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) (n : Nat) :
    drop (ofCursor c) (n + 1) = drop (ofCursor (c.ascii h (Plain.lt_of_plain _ hb))) n := by
  rw [FiniteStream.drop, next?_plain c h hb]

theorem toList_end (c : Utf8.Cursor s) (h : ¬c.pos < s.bytes.usize) : toList (ofCursor c) = [] := by
  have e : Utf8.Cursor.next? c = none := by unfold Utf8.Cursor.next?; split; contradiction; rfl
  have : next? (ofCursor c) = none := by
    show Splices.next? _ = _
    simp only [Splices.next?, Std.Stream.next?, Trigraphs.next?, e]
  exact next?_eq_none.mp this

theorem pos_ascii (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb) :
    (c.ascii h hb).pos.toNat = c.pos.toNat + 1 := Utf8.toNat_succ_of_lt s.small h

/-- Skip the bytes from `c` on that satisfy `q`, all plain. -/
@[specialize] def skip (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) :
    Utf8.Cursor s :=
  if h : c.pos < s.bytes.usize then
    have hlt := c.lt_of_lt_usize h
    if hb : q (s.bytes.uget c.pos hlt) then skip q hq (c.ascii hlt (Plain.lt_of_plain _ (hq _ hb)))
    else c
  else c
termination_by s.bytes.size - c.pos.toNat
decreasing_by rw [pos_ascii]; omega

/-- What `skip` read: characters of bytes that satisfy `q`, one per byte. -/
theorem skip_spec (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) :
    ∃ w : List Char, toList (ofCursor c) = w ++ toList (ofCursor (skip q hq c)) ∧
      (∀ x ∈ w, ∃ b, q b ∧ x = Char.ofUInt8 b) ∧
      drop (ofCursor c) w.length = ofCursor (skip q hq c) ∧
      (skip q hq c).pos.toNat = c.pos.toNat + w.length := by
  fun_induction skip q hq c with
  | case1 c h hlt hb ih =>
    obtain ⟨w, e₁, e₂, e₃, e₄⟩ := ih
    refine ⟨Char.ofUInt8 (byte c hlt) :: w, ?_, ?_, ?_, ?_⟩
    · rw [toList_plain c hlt (hq _ hb), e₁, List.cons_append]
    · rintro x (_ | ⟨_, hx⟩)
      · exact ⟨_, hb, rfl⟩
      · exact e₂ x hx
    · rw [List.length_cons, drop_plain c hlt (hq _ hb), e₃]
    · rw [e₄, pos_ascii, List.length_cons]; omega
  | case2 c h hlt hb => exact ⟨[], rfl, nofun, rfl, rfl⟩
  | case3 c h => exact ⟨[], rfl, nofun, rfl, rfl⟩

/-- Where `skip` stops: at the end, or at a byte that does not satisfy `q`. -/
theorem skip_stop (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (h : (skip q hq c).pos.toNat < s.bytes.size) : q (byte _ h) = false := by
  fun_induction skip q hq c with
  | case1 c _ _ _ ih => exact ih h
  | case2 c _ _ hb => exact Bool.eq_false_iff.mpr hb
  | case3 c h' => exact absurd (USize.lt_iff_toNat_lt.mpr (Utf8.toNat_usize s.small ▸ h)) h'

/-- The lexeme at `p` that ends at `d`, `n` characters on. -/
@[inline] def lexemeTo {L : List Char → Prop} (p : Phase2 s) (d : Utf8.Cursor s) (n : Nat)
    (h : ∃ w : List Char, toList p = w ++ toList (ofCursor d) ∧ drop p w.length = ofCursor d ∧
      n = w.length)
    (hm : MaxMunch L (toList p) (some (toList (ofCursor d)))) : Lexeme L p where
  after := ofCursor d
  offset := n
  offset_le := match h with | ⟨w, e, _, hn⟩ => by rw [hn, e, List.length_append]; omega
  drop_offset := match h with | ⟨w, e, _, hn⟩ => by rw [hn, e, List.drop_left]
  after_eq := match h with | ⟨_, _, e, hn⟩ => hn ▸ e.symm
  longest := hm

theorem toNat_sub {c d : Utf8.Cursor s} {n : Nat} (h : d.pos.toNat = c.pos.toNat + n) :
    (d.pos - c.pos).toNat = n := by
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega

/-- Where `skip` stops, as a count of characters. -/
theorem skip_offset (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) :
    ∃ w : List Char, toList (ofCursor c) = w ++ toList (ofCursor (skip q hq c)) ∧
      drop (ofCursor c) w.length = ofCursor (skip q hq c) ∧ ((skip q hq c).pos - c.pos).toNat = w.length :=
  match skip_spec q hq c with | ⟨w, e₁, _, e₃, e₄⟩ => ⟨w, e₁, e₃, toNat_sub e₄⟩

/-! ### White space -/

theorem space_munch (c : Utf8.Cursor s) (h : ¬(skip Plain.isSpace Plain.plain_of_space c).pos < s.bytes.usize ∨
      ∃ hlt, Plain.isPlain (byte (skip Plain.isSpace Plain.plain_of_space c) hlt)) :
    MaxMunch WhiteSpaces (toList (ofCursor c))
      (some (toList (ofCursor (skip Plain.isSpace Plain.plain_of_space c)))) := by
  obtain ⟨w, e₁, e₂, -, -⟩ := skip_spec Plain.isSpace Plain.plain_of_space c
  have hw : WhiteSpaces w := fun x hx => match e₂ x hx with
    | ⟨b, hb, e⟩ => e ▸ (Plain.space_iff b (Plain.plain_of_space b hb)).mp hb
  rw [e₁]
  rcases h with h | ⟨hlt, hb⟩
  · rw [toList_end _ h, List.append_nil]; exact .whole hw
  · rw [toList_plain _ hlt hb]
    refine MaxMunch.of_stop hw fun x hx => ?_
    have hs := skip_stop Plain.isSpace Plain.plain_of_space c hlt
    have := (Plain.space_iff _ hb).mpr (hx _ (List.mem_append_right _ (.head _)))
    rw [hs] at this; cases this

set_option maxHeartbeats 1000000 in
/-- **Specification**: the white space at `p`. -/
def space (p : Phase2 s) : Lexeme WhiteSpaces p := whiteSpaces.lexemeOfEmpty nofun p

/-- White space of plain bytes, if the byte after it is plain or the end. -/
@[inline] def spaceFast (p : Phase2 s) : Lexeme WhiteSpaces p :=
  let c := p.inner.inner
  let d := skip Plain.isSpace Plain.plain_of_space c
  if h : d.pos < s.bytes.usize then
    have hlt := d.lt_of_lt_usize h
    if hb : Plain.isPlain (s.bytes.uget d.pos hlt) then
      lexemeTo p d (d.pos - c.pos).toNat (skip_offset ..) (space_munch c (.inr ⟨hlt, hb⟩))
    else space p
  else lexemeTo p d (d.pos - c.pos).toNat (skip_offset ..) (space_munch c (.inl h))


/-! ### Comments and preprocessing tokens -/

/-- What a run read: its first byte, then `skip q`, one character per byte. -/
theorem run_offset (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt)) :
    ∃ w : List Char, toList (ofCursor c) = w ++ toList (ofCursor (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha)))) ∧
      drop (ofCursor c) w.length = ofCursor (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))) ∧
      ((skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).pos - c.pos).toNat = w.length := by
  obtain ⟨w, e₁, -, e₃, e₄⟩ := skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha))
  refine ⟨_ :: w, by rw [toList_plain c hlt ha, e₁, List.cons_append], ?_, toNat_sub ?_⟩
  · rw [List.length_cons, drop_plain c hlt ha, e₃]
  · rw [e₄, pos_ascii, List.length_cons]; omega

/-- The longest match of a run: its first byte, then `skip q`, which stops at the end or at a byte
satisfying `P`, given that its word is in `L` and that `L` has no word through such a byte. -/
theorem run_munch {L : List Char → Prop} (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b)
    (P : UInt8 → Bool) (hP : ∀ b, P b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt))
    (hL : ∀ w, (∀ y ∈ w, ∃ b, q b ∧ y = Char.ofUInt8 b) → L (Char.ofUInt8 (byte c hlt) :: w))
    (hstop : ∀ w b x, (∀ y ∈ w, ∃ b, q b ∧ y = Char.ofUInt8 b) → P b → q b = false →
      ¬L (Char.ofUInt8 (byte c hlt) :: w ++ Char.ofUInt8 b :: x))
    (h : ¬(skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).pos < s.bytes.usize ∨
      ∃ hd, P (byte (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))) hd)) :
    MaxMunch L (toList (ofCursor c))
      (some (toList (ofCursor (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha)))))) := by
  obtain ⟨w, e₁, e₂, -, -⟩ := skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha))
  rw [toList_plain c hlt ha, e₁]
  rcases h with h | ⟨hd, hb⟩
  · rw [toList_end _ h, List.append_nil]; exact .whole (hL w e₂)
  · rw [toList_plain _ hd (hP _ hb)]
    exact MaxMunch.of_stop (hL w e₂) fun x => hstop w _ x e₂ hb (skip_stop q hq _ hd)

theorem ident_of_nondigit : ∀ b, Plain.isNondigit b → Plain.isIdent b ∧ Plain.isPlain b :=
  Plain.all _ (by decide +kernel)
theorem number_of_digit : ∀ b, Plain.isDigit b → Plain.isPlain b := Plain.all _ (by decide +kernel)

/-- Where an identifier may stop: at a plain byte, but not a quote. -/
@[inline] def identStop (b : UInt8) : Bool := Plain.isPlain b && !Plain.isQuote b
/-- Where a preprocessing number may stop: at a plain byte, but not a sign. -/
@[inline] def numberStop (b : UInt8) : Bool := Plain.isPlain b && b != 0x2B && b != 0x2D

theorem identStop_plain (b : UInt8) (h : identStop b) : Plain.isPlain b := by
  simp only [identStop, Bool.and_eq_true] at h; exact h.1
theorem numberStop_plain (b : UInt8) (h : numberStop b) : Plain.isPlain b := by
  simp only [numberStop, Bool.and_eq_true] at h; exact h.1.1

theorem ident_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isNondigit (byte c hlt))
    (h : ¬(skip Plain.isIdent Plain.plain_of_ident
        (c.ascii hlt (Plain.lt_of_plain _ (ident_of_nondigit _ ha).2))).pos < s.bytes.usize ∨
      ∃ hd, identStop (byte (skip Plain.isIdent Plain.plain_of_ident
        (c.ascii hlt (Plain.lt_of_plain _ (ident_of_nondigit _ ha).2))) hd)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (skip Plain.isIdent Plain.plain_of_ident
        (c.ascii hlt (Plain.lt_of_plain _ (ident_of_nondigit _ ha).2)))))) := by
  have fa := Plain.nondigit _ ha
  refine run_munch _ _ identStop identStop_plain c hlt (ident_of_nondigit _ ha).2 (fun w hw => ?_)
    (fun w b x hw hb hq => ?_) h
  · refine .identifier _ (PreprocessingToken.Identifier.append (.nondigit _ (.inl ⟨_, fa.1.1, rfl⟩))
      fun y hy => ?_)
    obtain ⟨b, hb, rfl⟩ := hw y hy
    exact Plain.ident b hb
  · simp only [identStop, Bool.and_eq_true, Bool.not_eq_true'] at hb
    have := Plain.not_ident b hb.1 (by simp [hq]) (by simp [hb.2])
    exact PreprocessingToken.identifier_stop fa.1
      (fun y hy => match hw y hy with | ⟨b, hb, e⟩ => e ▸ Plain.ident b hb) this

theorem number_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isDigit (byte c hlt))
    (h : ¬(skip Plain.isNumber Plain.plain_of_number
        (c.ascii hlt (Plain.lt_of_plain _ (number_of_digit _ ha)))).pos < s.bytes.usize ∨
      ∃ hd, numberStop (byte (skip Plain.isNumber Plain.plain_of_number
        (c.ascii hlt (Plain.lt_of_plain _ (number_of_digit _ ha)))) hd)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (skip Plain.isNumber Plain.plain_of_number
        (c.ascii hlt (Plain.lt_of_plain _ (number_of_digit _ ha))))))) := by
  have fa := Plain.digit _ ha
  refine run_munch _ _ numberStop numberStop_plain c hlt (number_of_digit _ ha) (fun w hw => ?_)
    (fun w b x hw hb hq => ?_) h
  · refine .pp_number _ (PreprocessingToken.PPNumber.append (.digit _ fa.1.1) fun y hy => ?_)
    obtain ⟨b, hb, rfl⟩ := hw y hy
    exact Plain.number b hb
  · simp only [numberStop, Bool.and_eq_true] at hb
    have := Plain.not_number b hb.1.1 (by simp [hq]) hb.1.2 hb.2
    exact PreprocessingToken.number_stop fa.1 this

/-- From a punctuator's first byte, the longest punctuator is the longest preprocessing token. -/
theorem punct_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isPunct (byte c hlt)) (t : Lexeme Punctuator (ofCursor c)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList t.after)) := by
  have fa := Plain.punct _ ha
  have e := toList_plain c hlt (Plain.plain_of_punct _ ha)
  refine t.longest.mono (fun w r e' hw => ?_) (fun w hw => .punctuator w hw)
  rcases w with _ | ⟨a, v⟩
  · exact (PreprocessingToken.not_nil hw).elim
  · obtain ⟨rfl, -⟩ := List.cons.inj (e.symm.trans e')
    exact PreprocessingToken.punctuator_of fa.1 hw

/-- A punctuator that no punctuator continues is the longest preprocessing token. -/
theorem solo_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isSolo (byte c hlt)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (c.ascii hlt (Plain.lt_of_plain _
        (Plain.plain_of_punct _ (Plain.solo _ ha).1)))))) := by
  have ⟨hpu, hc⟩ := Plain.solo _ ha
  have fa := Plain.punct _ hpu
  rw [toList_plain c hlt (Plain.plain_of_punct _ hpu)]
  exact MaxMunch.single (.punctuator _ (Punctuator.single fa.1.1)) fun v hv =>
    PreprocessingToken.Punctuator.solo hc (PreprocessingToken.punctuator_of fa.1 hv)

theorem solo_offset (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isPlain (byte c hlt)) :
    ∃ w : List Char, toList (ofCursor c) = w ++ toList (ofCursor (c.ascii hlt (Plain.lt_of_plain _ ha))) ∧
      drop (ofCursor c) w.length = ofCursor (c.ascii hlt (Plain.lt_of_plain _ ha)) ∧ 1 = w.length :=
  ⟨[_], toList_plain c hlt ha, drop_plain c hlt ha 0, rfl⟩

/-! ### Literals -/

/-- A literal of plain bytes: its opening quote, `skip q`, then its closing quote. -/
theorem quoted_offset (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt))
    (hd : (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).pos.toNat < s.bytes.size)
    (he : Plain.isPlain (byte _ hd)) :
    ∃ w : List Char, toList (ofCursor c) =
        w ++ toList (ofCursor ((skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).ascii hd
          (Plain.lt_of_plain _ he))) ∧
      drop (ofCursor c) w.length = ofCursor ((skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).ascii
        hd (Plain.lt_of_plain _ he)) ∧
      (((skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).ascii hd (Plain.lt_of_plain _ he)).pos -
        c.pos).toNat = w.length := by
  obtain ⟨w, e₁, -, e₃, e₄⟩ := skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha))
  refine ⟨Char.ofUInt8 (byte c hlt) :: (w ++ [Char.ofUInt8 (byte _ hd)]), ?_, ?_, toNat_sub ?_⟩
  · rw [toList_plain c hlt ha, e₁, toList_plain _ hd he]; simp
  · rw [List.length_cons, drop_plain c hlt ha, List.length_append, List.length_singleton, drop_add,
      e₃, drop_plain _ hd he 0]; rfl
  · rw [pos_ascii, e₄, pos_ascii]; simp; omega

/-- A literal of plain bytes is at least its two quotes long. -/
theorem quoted_long (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt))
    (hd : (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).pos.toNat < s.bytes.size)
    (he : Plain.isPlain (byte _ hd)) :
    (((skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).ascii hd (Plain.lt_of_plain _ he)).pos -
      c.pos).toNat ≠ 1 := by
  obtain ⟨w, -, -, -, e₄⟩ := skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha))
  rw [toNat_sub (n := w.length + 2) (by rw [pos_ascii, e₄, pos_ascii]; omega)]; omega

/-- **A string literal of plain bytes** is the longest preprocessing token. -/
theorem string_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = 0x22) (ha' : Plain.isPlain (byte c hlt))
    (hd : (skip Plain.isSChar (fun b h => (Plain.schar b h).1)
      (c.ascii hlt (Plain.lt_of_plain _ ha'))).pos.toNat < s.bytes.size)
    (he : byte _ hd = 0x22) (he' : Plain.isPlain (byte _ hd)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor ((skip Plain.isSChar (fun b h => (Plain.schar b h).1)
        (c.ascii hlt (Plain.lt_of_plain _ ha'))).ascii hd (Plain.lt_of_plain _ he'))))) := by
  obtain ⟨w, e₁, e₂, -, -⟩ := skip_spec Plain.isSChar (fun b h => (Plain.schar b h).1)
    (c.ascii hlt (Plain.lt_of_plain _ ha'))
  have hw : ∀ y ∈ w, y ≠ '"' ∧ y ≠ '\\' ∧ y ≠ '\n' := fun y hy =>
    match e₂ y hy with | ⟨b, hb, e⟩ => e ▸ (Plain.schar b hb).2
  have : Char.ofUInt8 0x22 = '"' := by decide
  rw [toList_plain c hlt ha', e₁, toList_plain _ hd he', ha, he, this,
    show ∀ r, '"' :: (w ++ '"' :: r) = '"' :: (w ++ ['"']) ++ r by simp]
  exact MaxMunch.of_longest (.string_literal _ (PreprocessingToken.StringLiteral.of_chars hw))
    fun _ _ => PreprocessingToken.string_stop hw

/-- **A character constant of plain bytes** is the longest preprocessing token. -/
theorem char_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = 0x27) (ha' : Plain.isPlain (byte c hlt))
    (hd : (skip Plain.isCChar (fun b h => (Plain.cchar b h).1)
      (c.ascii hlt (Plain.lt_of_plain _ ha'))).pos.toNat < s.bytes.size)
    (he : byte _ hd = 0x27) (he' : Plain.isPlain (byte _ hd))
    (hn : (skip Plain.isCChar (fun b h => (Plain.cchar b h).1)
      (c.ascii hlt (Plain.lt_of_plain _ ha'))).pos ≠ (c.ascii hlt (Plain.lt_of_plain _ ha')).pos) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor ((skip Plain.isCChar (fun b h => (Plain.cchar b h).1)
        (c.ascii hlt (Plain.lt_of_plain _ ha'))).ascii hd (Plain.lt_of_plain _ he'))))) := by
  obtain ⟨w, e₁, e₂, -, e₄⟩ := skip_spec Plain.isCChar (fun b h => (Plain.cchar b h).1)
    (c.ascii hlt (Plain.lt_of_plain _ ha'))
  have hw : ∀ y ∈ w, y ≠ '\'' ∧ y ≠ '\\' ∧ y ≠ '\n' := fun y hy =>
    match e₂ y hy with | ⟨b, hb, e⟩ => e ▸ (Plain.cchar b hb).2
  have hne : w ≠ [] := fun h => hn (USize.toNat_inj.mp (by rw [e₄, h]; rfl))
  have : Char.ofUInt8 0x27 = '\'' := by decide
  rw [toList_plain c hlt ha', e₁, toList_plain _ hd he', ha, he, this,
    show ∀ r, '\'' :: (w ++ '\'' :: r) = '\'' :: (w ++ ['\'']) ++ r by simp]
  exact MaxMunch.of_longest
    (.character_constant _ (PreprocessingToken.CharacterConstant.of_chars hw hne))
    fun _ _ => PreprocessingToken.char_stop hw

set_option maxHeartbeats 2000000 in
/-- **Specification**: the comment or preprocessing token at `p`. (Specializing the verified
lexers to `Phase2` takes the compiler a while.) -/
def element? (header : Bool) (p : Phase2 s) : Option (Element header p) := _root_.element? header p

/-- The comment or preprocessing token at `p`, each branch with its proof that it is `element?`:
identifiers, numbers, literals and punctuators of plain bytes are read here, the rest by the
verified lexers.
The type is the specification: `{x // x = element? header p}` has one inhabitant. -/
@[inline] def elementSub (header : Bool) (p : Phase2 s) : {x // x = element? header p} :=
  let c := p.inner.inner
  if h : c.pos < s.bytes.usize then
    have hlt := c.lt_of_lt_usize h
    let a := s.bytes.uget c.pos hlt
    if ha : Plain.isNondigit a then
      have fa := Plain.nondigit _ ha
      have hp := (ident_of_nondigit _ ha).2
      let d := skip Plain.isIdent Plain.plain_of_ident (c.ascii hlt (Plain.lt_of_plain _ hp))
      if hd : d.pos < s.bytes.usize then
        have hdlt := d.lt_of_lt_usize hd
        if he : identStop (s.bytes.uget d.pos hdlt) then
          let t := lexemeTo p d (d.pos - c.pos).toNat (run_offset _ _ c hlt hp)
            (ident_munch c hlt ha (.inr ⟨hdlt, he⟩))
          ⟨some (.ppToken t), (element?_of_ppToken t (toList_plain c hlt hp) fa.2).symm⟩
        else ⟨element? header p, rfl⟩
      else
        let t := lexemeTo p d (d.pos - c.pos).toNat (run_offset _ _ c hlt hp)
          (ident_munch c hlt ha (.inl hd))
        ⟨some (.ppToken t), (element?_of_ppToken t (toList_plain c hlt hp) fa.2).symm⟩
    else if ha : Plain.isDigit a then
      have fa := Plain.digit _ ha
      have hp := number_of_digit _ ha
      let d := skip Plain.isNumber Plain.plain_of_number (c.ascii hlt (Plain.lt_of_plain _ hp))
      if hd : d.pos < s.bytes.usize then
        have hdlt := d.lt_of_lt_usize hd
        if he : numberStop (s.bytes.uget d.pos hdlt) then
          let t := lexemeTo p d (d.pos - c.pos).toNat (run_offset _ _ c hlt hp)
            (number_munch c hlt ha (.inr ⟨hdlt, he⟩))
          ⟨some (.ppToken t), (element?_of_ppToken t (toList_plain c hlt hp) fa.2).symm⟩
        else ⟨element? header p, rfl⟩
      else
        let t := lexemeTo p d (d.pos - c.pos).toNat (run_offset _ _ c hlt hp)
          (number_munch c hlt ha (.inl hd))
        ⟨some (.ppToken t), (element?_of_ppToken t (toList_plain c hlt hp) fa.2).symm⟩
    else if ha : a = 0x22 then
      have hp : Plain.isPlain a := by rw [ha]; rfl
      let d := skip Plain.isSChar (fun b h => (Plain.schar b h).1) (c.ascii hlt (Plain.lt_of_plain _ hp))
      if hd : d.pos < s.bytes.usize then
        have hdlt := d.lt_of_lt_usize hd
        if he : s.bytes.uget d.pos hdlt = 0x22 then
          have he' : Plain.isPlain (s.bytes.uget d.pos hdlt) := by rw [he]; rfl
          let t := lexemeTo p (d.ascii hdlt (Plain.lt_of_plain _ he'))
            ((d.ascii hdlt (Plain.lt_of_plain _ he')).pos - c.pos).toNat
            (quoted_offset _ _ c hlt hp hdlt he') (string_munch c hlt ha hp hdlt he he')
          ⟨some (.ppToken t), (element?_of_ppToken_long t (toList_plain c hlt hp)
            (show Char.ofUInt8 a ≠ '/' by rw [ha]; decide) (quoted_long _ _ c hlt hp hdlt he')).symm⟩
        else ⟨element? header p, rfl⟩
      else ⟨element? header p, rfl⟩
    else if ha : a = 0x27 then
      have hp : Plain.isPlain a := by rw [ha]; rfl
      let c₁ := c.ascii hlt (Plain.lt_of_plain _ hp)
      let d := skip Plain.isCChar (fun b h => (Plain.cchar b h).1) c₁
      if hd : d.pos < s.bytes.usize then
        have hdlt := d.lt_of_lt_usize hd
        if he : s.bytes.uget d.pos hdlt = 0x27 ∧ d.pos ≠ c₁.pos then
          have he' : Plain.isPlain (s.bytes.uget d.pos hdlt) := by rw [he.1]; rfl
          let t := lexemeTo p (d.ascii hdlt (Plain.lt_of_plain _ he'))
            ((d.ascii hdlt (Plain.lt_of_plain _ he')).pos - c.pos).toNat
            (quoted_offset _ _ c hlt hp hdlt he') (char_munch c hlt ha hp hdlt he.1 he' he.2)
          ⟨some (.ppToken t), (element?_of_ppToken_long t (toList_plain c hlt hp)
            (show Char.ofUInt8 a ≠ '/' by rw [ha]; decide) (quoted_long _ _ c hlt hp hdlt he')).symm⟩
        else ⟨element? header p, rfl⟩
      else ⟨element? header p, rfl⟩
    else if hs : Plain.isSolo a then
      have hp := Plain.plain_of_punct _ (Plain.solo _ hs).1
      have fa := Plain.punct _ (Plain.solo _ hs).1
      let t := lexemeTo p (c.ascii hlt (Plain.lt_of_plain _ hp)) 1 (solo_offset c hlt hp)
        (solo_munch c hlt hs)
      ⟨some (.ppToken t), (element?_of_ppToken t (toList_plain c hlt hp) fa.2).symm⟩
    else if ha : Plain.isPunct a then
      have fa := Plain.punct _ ha
      match PreprocessingToken.punct.lexeme? p with
      | some t =>
        let t : Lexeme (PreprocessingToken header) p := ⟨t.toPos, punct_munch c hlt ha t⟩
        ⟨some (.ppToken t), (element?_of_ppToken t (toList_plain c hlt (Plain.plain_of_punct _ ha))
          fa.2).symm⟩
      | none => ⟨element? header p, rfl⟩
    else ⟨element? header p, rfl⟩
  else ⟨element? header p, rfl⟩

/-- What runs for `element?`. -/
@[inline] def elementFast? (header : Bool) (p : Phase2 s) : Option (Element header p) :=
  (elementSub header p).val

/-- Phase 3 by the verified lexers alone, compiled before `@[csimp]` below: to measure against. -/
@[instance_reducible] def model : Phase3 (Phase2 s) := ⟨space, element?, fun _ _ => rfl⟩

/-- **The white space at a position is unique**, so any code for it is the specification. -/
@[csimp] theorem space_eq_spaceFast : @space = @spaceFast :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

/-- **Each branch of `elementSub` carries its proof.** -/
@[csimp] theorem element?_eq_elementFast? : @element? = @elementFast? :=
  funext fun _ => funext fun header => funext fun p => (elementSub header p).property.symm

end Phase2

/-- Phase 3 over phases 1 and 2 is the specification, which runs as the fast path. -/
instance {s : Utf8.Source} : Phase3 (Phase2 s) where
  space := Phase2.space
  element? := Phase2.element?
  element?_eq _ _ := rfl
