import C17.Impl.Model
import C17.Impl.Plain

/-! # The fast path: phase 3 over plain bytes

Most bytes of a C source file are *plain* (`Plain.isPlain`): ASCII, but neither `?`, which may
start a trigraph sequence, nor `\`, which may start a line splice or a universal character name.
Over a plain byte the stream of phases 1 and 2 (`Phase2`) yields the byte as a character and moves
one byte on (`Phase2.next?_plain`): no decoding, no lookahead. So white space, comments,
identifiers, preprocessing numbers, literals and punctuators of plain bytes can be read a byte at a
time, when the byte after them is plain too, or the end. What such a reader reads is a `Span`, and
spans compose.

Each fast reader returns a `Lexeme` with its own proof that it is the longest, and falls back to the
verified lexers wherever its condition fails. Lexemes are unique (`Lexeme` is a `Subsingleton`), so
the fast readers *equal* the verified ones on every input, and `@[csimp]` has compiled code use
them: `Phase2.space` and `Phase2.element?` are the specification, `Phase2.spaceFast` and
`Phase2.elementFast?` what runs. The common case is fast by proof, and the worst case is the
verified lexers, by the same proof. The specification, `Phase2.space` and `Phase2.element?`, is in
`C17.Impl.Model`, so that its code, the verified lexers specialized to these streams, compiles
alongside this module.

**Panic and allocation discipline** (see `design.md`): all fast readers are total and panic-free
(every byte read carries a proof of `c.pos.toNat < s.bytes.size`). Unavoidable Lean 4 heap
allocations occur only in boxed return wrappers (`lexemeSpan` constructing `Lexeme`, `skipBlock`
returning `Option.some`, `mkPP` wrapping `Option`/`Element`) and when a non-plain byte falls back
to the verified model lexers. -/

namespace FiniteStream.Phase2

variable {s : Utf8.Source}

/-- The stream at a cursor. -/
abbrev ofCursor (c : Utf8.Cursor s) : Phase2 s := ⟨⟨c⟩⟩
/-- The byte at the cursor. -/
abbrev byte (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) : UInt8 := s.bytes[c.pos.toNat]

/-- **Over a plain byte, phases 1 and 2 yield the byte and move one byte on.** -/
theorem next?_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) :
    next? (ofCursor c) =
      some (Char.ofUInt8 (byte c h), ofCursor (c.ascii h (Plain.lt_of_plain _ hb))) :=
  match Plain.plain_ne _ hb with
  | ⟨hq, hs⟩ =>
    Splices.next?_of_ne (Trigraphs.next?_of_ne (c.next?_ascii h (Plain.lt_of_plain _ hb)) hq) hs

theorem toList_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) :
    toList (ofCursor c) =
      Char.ofUInt8 (byte c h) :: toList (ofCursor (c.ascii h (Plain.lt_of_plain _ hb))) :=
  toList_of_next? (next?_plain c h hb)

theorem drop_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) (n : Nat) :
    drop (ofCursor c) (n + 1) = drop (ofCursor (c.ascii h (Plain.lt_of_plain _ hb))) n :=
  drop_succ_of_next? (next?_plain c h hb) n

/-- At the end of the bytes, the stream is empty. -/
theorem toList_end (c : Utf8.Cursor s) (h : ¬c.pos < s.usize) : toList (ofCursor c) = [] :=
  next?_eq_none.mp (Splices.next?_of_none (Trigraphs.next?_of_none
    (dite_eq_right h : Utf8.Cursor.next? c = none)))

theorem pos_ascii (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb) :
    (c.ascii h hb).pos.toNat = c.pos.toNat + 1 := Utf8.toNat_succ_of_lt s.small h

/-- The distance from `c` to a cursor `n` bytes on is `n`. -/
theorem toNat_sub {c d : Utf8.Cursor s} {n : Nat} (h : d.pos.toNat = c.pos.toNat + n) :
    (d.pos - c.pos).toNat = n :=
  (USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))).trans (by omega)

/-! ### Spans of plain bytes -/

/-- From cursor `c` to cursor `d`, the stream reads `w`, one character per byte. -/
structure Span (c d : Utf8.Cursor s) (w : List Char) : Prop where
  toList_eq : toList (ofCursor c) = w ++ toList (ofCursor d)
  drop_eq : drop (ofCursor c) w.length = ofCursor d
  pos_eq : d.pos.toNat = c.pos.toNat + w.length

theorem Span.refl (c : Utf8.Cursor s) : Span c c [] := ⟨rfl, rfl, rfl⟩

/-- One plain byte. -/
theorem Span.step (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) :
    Span c (c.ascii h (Plain.lt_of_plain _ hb)) [Char.ofUInt8 (byte c h)] :=
  ⟨toList_plain c h hb, drop_plain c h hb 0, pos_ascii c h _⟩

/-- Spans compose. -/
theorem Span.trans {c d e : Utf8.Cursor s} {w₁ w₂ : List Char}
    (h₁ : Span c d w₁) (h₂ : Span d e w₂) : Span c e (w₁ ++ w₂) where
  toList_eq :=
    calc toList (ofCursor c)
     _ = w₁ ++ toList (ofCursor d) := h₁.toList_eq
     _ = w₁ ++ (w₂ ++ toList (ofCursor e)) := congrArg (w₁ ++ ·) h₂.toList_eq
     _ = w₁ ++ w₂ ++ toList (ofCursor e) := (w₁.append_assoc w₂ _).symm
  drop_eq :=
    calc drop (ofCursor c) (w₁ ++ w₂).length
     _ = drop (ofCursor c) (w₁.length + w₂.length) := congrArg (drop (ofCursor c)) List.length_append
     _ = drop (drop (ofCursor c) w₁.length) w₂.length := drop_add _ _ _
     _ = drop (ofCursor d) w₂.length := congrArg (drop · w₂.length) h₁.drop_eq
     _ = ofCursor e := h₂.drop_eq
  pos_eq :=
    calc e.pos.toNat
     _ = d.pos.toNat + w₂.length := h₂.pos_eq
     _ = c.pos.toNat + w₁.length + w₂.length := congrArg (· + w₂.length) h₁.pos_eq
     _ = c.pos.toNat + (w₁.length + w₂.length) := Nat.add_assoc ..
     _ = c.pos.toNat + (w₁ ++ w₂).length := congrArg (_ + ·) List.length_append.symm

/-- Two plain bytes. -/
theorem Span.step₂ (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h))
    (h1 : (c.ascii h (Plain.lt_of_plain _ hb)).pos.toNat < s.bytes.size)
    (hb1 : Plain.isPlain (byte _ h1)) :
    Span c ((c.ascii h (Plain.lt_of_plain _ hb)).ascii h1 (Plain.lt_of_plain _ hb1))
      [Char.ofUInt8 (byte c h), Char.ofUInt8 (byte _ h1)] :=
  (Span.step c h hb).trans (Span.step _ h1 hb1)

/-- A span of other characters, equal. -/
theorem Span.cast {c d : Utf8.Cursor s} {w w' : List Char} (h : Span c d w) (e : w = w') :
    Span c d w' :=
  Eq.subst (motive := Span c d) e h

/-- One plain byte, by its value. -/
theorem Span.ofEq (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h)) {a : UInt8} {x : Char} (ha : byte c h = a)
    (hx : Char.ofUInt8 a = x := by decide) : Span c (c.ascii h (Plain.lt_of_plain _ hb)) [x] :=
  (Span.step c h hb).cast (congrArg ([·]) (Plain.char_of_eq ha hx))

/-- Two plain bytes, by their values. -/
theorem Span.ofEq₂ (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size)
    (hb : Plain.isPlain (byte c h))
    (h1 : (c.ascii h (Plain.lt_of_plain _ hb)).pos.toNat < s.bytes.size)
    (hb1 : Plain.isPlain (byte _ h1)) {a b : UInt8} {x y : Char} (ha : byte c h = a)
    (ha1 : byte _ h1 = b) (hx : Char.ofUInt8 a = x := by decide)
    (hy : Char.ofUInt8 b = y := by decide) :
    Span c ((c.ascii h (Plain.lt_of_plain _ hb)).ascii h1 (Plain.lt_of_plain _ hb1)) [x, y] :=
  (Span.step₂ c h hb h1 hb1).cast
    ((congrArg (fun x => [x, _]) (Plain.char_of_eq ha hx)).trans
      (congrArg (fun y => [_, y]) (Plain.char_of_eq ha1 hy)))

/-- A span's length, as the distance between its cursors. -/
theorem Span.toOffset {c d : Utf8.Cursor s} {w : List Char} (h : Span c d w) :
    (d.pos - c.pos).toNat = w.length := toNat_sub h.pos_eq

/-- The lexeme at `p` that ends at `d`, `n` characters on. -/
@[inline]
def lexemeSpan {L : List Char → Prop} (p : Phase2 s) (d : Utf8.Cursor s) (n : Nat)
    (h : ∃ w : List Char, Span p.inner.inner d w ∧ n = w.length)
    (hm : MaxMunch L (toList p) (some (toList (ofCursor d)))) : Lexeme L p where
  after := ofCursor d
  offset := n
  offset_le := match h with | ⟨_, hs, hn⟩ => by simp [hn, hs.toList_eq]
  drop_offset := match h with | ⟨_, hs, hn⟩ => by simp [hn, hs.toList_eq]
  after_eq := match n, h with | _, ⟨_, hs, rfl⟩ => hs.drop_eq.symm
  longest := hm

/-- A word of `L` read from `c` to `d` is the longest, if `d` is the end, or a plain byte through
which no word of `L` goes on. -/
theorem munch_of_stop {L : List Char → Prop} {c d : Utf8.Cursor s} {w : List Char}
    (hs : Span c d w) (hw : L w)
    (hstop : ¬d.pos < s.usize ∨ ∃ hd : d.pos.toNat < s.bytes.size,
      Plain.isPlain (byte d hd) ∧ ∀ x, ¬L (w ++ Char.ofUInt8 (byte d hd) :: x)) :
    MaxMunch L (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  Eq.subst (motive := fun x => MaxMunch L x _) hs.toList_eq.symm $ match hstop with
  | .inl hend => Eq.subst (motive := fun r => MaxMunch L (w ++ r) (some r)) (toList_end d hend).symm
      (Eq.subst (motive := fun x => MaxMunch L x (some [])) w.append_nil.symm (.whole hw))
  | .inr ⟨hd, hbp, hno⟩ => Eq.subst (motive := fun r => MaxMunch L (w ++ r) (some r))
      (toList_plain d hd hbp).symm (MaxMunch.of_stop hw hno)

/-- A word of `L` read from `c` to `d` that no word of `L` goes on from is the longest. -/
theorem munch_of_longest {L : List Char → Prop} {c d : Utf8.Cursor s} {w : List Char}
    (hs : Span c d w) (hw : L w) (h : ∀ e x, ¬L (w ++ e :: x)) :
    MaxMunch L (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  Eq.subst (motive := fun x => MaxMunch L x _) hs.toList_eq.symm (MaxMunch.of_longest hw h)

/-- `ok` if `d` is the end or at a byte that satisfies `P`, else `fail`. -/
@[inline]
def withStop {α : Type} (d : Utf8.Cursor s) (P : UInt8 → Bool)
    (ok : (¬d.pos < s.usize ∨ ∃ hd : d.pos.toNat < s.bytes.size, P (byte d hd)) → α)
    (fail : Unit → α) : α :=
  if hd : d.pos < s.usize then
    have hdlt := d.lt_of_lt_usize hd
    if he : P (s.bytes.uget d.pos hdlt) then ok (.inr ⟨hdlt, he⟩) else fail ()
  else ok (.inl hd)

/-! ### Runs of plain bytes -/

/-- Skip the bytes from `c` on that satisfy `q`, all plain. -/
@[specialize]
def skip (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) :
    Utf8.Cursor s :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    if hb : q (s.bytes.uget c.pos hlt) then
      skip q hq (c.ascii hlt (Plain.lt_of_plain _ (hq _ hb)))
    else c
  else c
termination_by s.bytes.size - c.pos.toNat
decreasing_by exact Nat.sub_lt_of_eq_add hlt Nat.one_pos (pos_ascii c hlt _)

/-- What `skip` read: characters of bytes that satisfy `q`, one per byte. -/
theorem skip_spec (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) :
    ∃ w : List Char, Span c (skip q hq c) w ∧ ∀ x ∈ w, ∃ b, q b ∧ x = Char.ofUInt8 b :=
  skip.induct_unfolding q hq
    (fun c d => ∃ w : List Char, Span c d w ∧ ∀ x ∈ w, ∃ b, q b ∧ x = Char.ofUInt8 b)
    (fun c _ hlt hb ⟨w, hs, hw⟩ =>
      ⟨Char.ofUInt8 (byte c hlt) :: w, (Span.step c hlt (hq _ hb)).trans hs,
        fun | _, .head _ => ⟨_, hb, rfl⟩ | x, .tail _ hx => hw x hx⟩)
    (fun _ _ _ _ => ⟨[], .refl _, nofun⟩) (fun _ _ => ⟨[], .refl _, nofun⟩) c

/-- Where `skip` stops: at the end, or at a byte that does not satisfy `q`. -/
theorem skip_stop (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (h : (skip q hq c).pos.toNat < s.bytes.size) : q (byte _ h) = false :=
  skip.induct_unfolding q hq (fun _ d => ∀ h : d.pos.toNat < s.bytes.size, q (byte d h) = false)
    (fun _ _ _ _ ih => ih) (fun _ _ _ hb _ => Bool.eq_false_iff.mpr hb)
    (fun _ h' h =>
      absurd (USize.lt_iff_toNat_lt.mpr (Eq.subst (motive := (_ < ·)) s.toNat_usize.symm h)) h')
    c h

/-- What a run read: its first byte, then `skip q`. -/
theorem span_step_skip (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt)) :
    let d := skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))
    ∃ w : List Char, Span c d w ∧ (d.pos - c.pos).toNat = w.length :=
  match skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha)) with
  | ⟨w, hs, _⟩ => let hs' := (Span.step c hlt ha).trans hs; ⟨_ :: w, hs', hs'.toOffset⟩

/-- What a literal of plain bytes read: its opening quote, `skip q`, then its closing quote; so at
least the two quotes. -/
theorem span_quoted (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt))
    (hd : (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).pos.toNat < s.bytes.size)
    (he : Plain.isPlain (byte _ hd)) :
    let d' := (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).ascii hd (Plain.lt_of_plain _ he)
    (∃ w : List Char, Span c d' w ∧ (d'.pos - c.pos).toNat = w.length) ∧
      (d'.pos - c.pos).toNat ≠ 1 :=
  match skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha)) with
  | ⟨w, hs, _⟩ =>
    let hs' := ((Span.step c hlt ha).trans hs).trans (Span.step _ hd he)
    ⟨⟨_, hs', hs'.toOffset⟩, fun e => absurd (hs'.toOffset.symm.trans e) (by simp)⟩

/-! ### White space -/

/-- White space of plain bytes is the longest, if the byte after it is plain or the end. -/
theorem space_munch (c : Utf8.Cursor s)
    (h : ¬(skip Plain.isSpace Plain.plain_of_space c).pos < s.usize ∨
      ∃ hlt, Plain.isPlain (byte (skip Plain.isSpace Plain.plain_of_space c) hlt)) :
    MaxMunch WhiteSpaces (toList (ofCursor c))
      (some (toList (ofCursor (skip Plain.isSpace Plain.plain_of_space c)))) :=
  match skip_spec Plain.isSpace Plain.plain_of_space c with
  | ⟨_, hs, hw⟩ =>
    munch_of_stop hs (fun x hx => match x, hw x hx with
        | _, ⟨b, hb, rfl⟩ => (Plain.space_iff b (Plain.plain_of_space b hb)).mp hb)
      (h.imp id fun ⟨hlt, hb⟩ => ⟨hlt, hb, fun _ hx =>
        Bool.false_ne_true ((skip_stop Plain.isSpace Plain.plain_of_space c hlt).symm.trans
          ((Plain.space_iff _ hb).mpr (hx _ (List.mem_append_right _ (.head _)))))⟩)

/-- Which branch of the fast path returned: a reader that accepted its lexeme, or, `…Model`, the
verified lexers, after the reader gave up or when no reader starts with the byte (`model`). The
tracepoints of `spaceFastK` and `elementSubK` report it. -/
inductive Route where
  | space | spaceModel
  | ident | identModel | number | numberModel | string | stringModel | char | charModel
  | solo | punct1 | punct2 | punctTrie | punctModel
  | lineComment | lineCommentModel | blockComment | blockCommentModel | slashModel
  | dot | dotModel | lt | ltModel | model

/-- White space of plain bytes, if the byte after it is plain or the end; `k` is a tracepoint, as in
`elementSubK`. -/
@[inline]
def spaceFastK {α : Type} (p : Phase2 s) (k : Route → Lexeme WhiteSpaces p → α) : α :=
  let c := p.inner.inner
  let d := skip Plain.isSpace Plain.plain_of_space c
  withStop d Plain.isPlain
    (fun h => k .space $ lexemeSpan p d (d.pos - c.pos).toNat
      (match skip_spec Plain.isSpace Plain.plain_of_space c with
        | ⟨w, hs, _⟩ => ⟨w, hs, hs.toOffset⟩)
      (space_munch c h))
    (fun _ => k .spaceModel (space p))

/-- `spaceFastK` without its tracepoints. -/
@[inline]
def spaceFast (p : Phase2 s) : Lexeme WhiteSpaces p := spaceFastK p fun _ x => x

/-! ### Comments and preprocessing tokens -/

/-- The longest match of a run: its first byte, then `skip q`, which stops at the end or at a byte
satisfying `P`, given that its word is in `L` and that `L` has no word through such a byte. -/
theorem run_munch {L : List Char → Prop} (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b)
    (P : UInt8 → Bool) (hP : ∀ b, P b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt))
    (hL : ∀ w, (∀ y ∈ w, ∃ b, q b ∧ y = Char.ofUInt8 b) → L (Char.ofUInt8 (byte c hlt) :: w))
    (hstop : ∀ w b x, (∀ y ∈ w, ∃ b, q b ∧ y = Char.ofUInt8 b) → P b → q b = false →
      ¬L (Char.ofUInt8 (byte c hlt) :: w ++ Char.ofUInt8 b :: x))
    (h : ¬(skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))).pos < s.usize ∨
      ∃ hd, P (byte (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha))) hd)) :
    MaxMunch L (toList (ofCursor c))
      (some (toList (ofCursor (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha)))))) :=
  match skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha)) with
  | ⟨w, hs, hw⟩ =>
    munch_of_stop ((Span.step c hlt ha).trans hs) (hL w hw)
      (h.imp id fun ⟨hd, hb⟩ => ⟨hd, hP _ hb, fun x => hstop w _ x hw hb (skip_stop q hq _ hd)⟩)

/-- **An identifier of plain bytes** is the longest preprocessing token, if the byte after it is
`identStop` or the end. -/
theorem ident_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isNondigit (byte c hlt))
    (h :
      let d := skip Plain.isIdent Plain.plain_of_ident
        (c.ascii hlt (Plain.lt_of_plain _ (Plain.ident_of_nondigit _ ha).2))
      ¬d.pos < s.usize ∨ ∃ hd, Plain.identStop (byte d hd)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (skip Plain.isIdent Plain.plain_of_ident
        (c.ascii hlt (Plain.lt_of_plain _ (Plain.ident_of_nondigit _ ha).2)))))) :=
  have fa := Plain.nondigit _ ha
  run_munch _ _ Plain.identStop Plain.identStop_plain c hlt (Plain.ident_of_nondigit _ ha).2
    (fun _ hw => .identifier _ (Identifier.append
      (.nondigit _ (.inl ⟨_, fa.1.1, rfl⟩))
      fun y hy => match y, hw y hy with | _, ⟨b, hb, rfl⟩ => Plain.ident b hb))
    (fun _ b _ hw hb hq =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
      PreprocessingToken.identifier_stop fa.1
        (fun y hy => match y, hw y hy with | _, ⟨b, hb, rfl⟩ => Plain.ident b hb)
        (Plain.not_ident b h1 (by simp [hq]) h2)) h

/-- **A preprocessing number of plain bytes** is the longest preprocessing token, if the byte
after it is `numberStop` or the end. -/
theorem number_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isDigit (byte c hlt))
    (h :
      let d := skip Plain.isNumber Plain.plain_of_number
        (c.ascii hlt (Plain.lt_of_plain _ (Plain.number_of_digit _ ha)))
      ¬d.pos < s.usize ∨ ∃ hd, Plain.numberStop (byte d hd)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (skip Plain.isNumber Plain.plain_of_number
        (c.ascii hlt (Plain.lt_of_plain _ (Plain.number_of_digit _ ha))))))) :=
  have fa := Plain.digit _ ha
  run_munch _ _ Plain.numberStop Plain.numberStop_plain c hlt (Plain.number_of_digit _ ha)
    (fun _ hw => .pp_number _ (PPNumber.append (.digit _ fa.1.1)
      fun y hy => match y, hw y hy with | _, ⟨b, hb, rfl⟩ => Plain.number b hb))
    (fun _ b _ _ hb hq =>
      let ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hb
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      PreprocessingToken.number_stop fa.1 (Plain.not_number b h1 (by simp [hq]) h2 h3)) h

/-- From a punctuator's first byte, the longest punctuator is the longest preprocessing token. -/
theorem punct_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isPunct (byte c hlt)) (t : Lexeme Punctuator (ofCursor c)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList t.after)) :=
  have fa := Plain.punct _ ha
  have e := toList_plain c hlt (Plain.plain_of_punct _ ha)
  t.longest.mono (fun
    | [], _, _, hw => (PreprocessingToken.not_nil hw).elim
    | _ :: _, _, e', hw => match List.cons.inj (e.symm.trans e') with
        | ⟨rfl, _⟩ => PreprocessingToken.punctuator_of fa.1 hw)
    fun w hw => .punctuator w hw

/-- A punctuator that no punctuator continues is the longest preprocessing token. -/
theorem solo_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isSolo (byte c hlt)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (c.ascii hlt (Plain.lt_of_plain _
        (Plain.plain_of_punct _ (Plain.solo _ ha).1)))))) :=
  match Plain.solo _ ha, Plain.punct _ (Plain.solo _ ha).1 with
  | ⟨hpu, hc⟩, fa => munch_of_longest (Span.step c hlt (Plain.plain_of_punct _ hpu))
      (.punctuator _ (Punctuator.single fa.1.1)) fun _ _ hv =>
        nomatch Punctuator.solo hc (PreprocessingToken.punctuator_of fa.1 hv)

/-- **A string literal or character constant of plain bytes**, between two quotes, is the longest
preprocessing token, given by `hL` that its word is one and that no longer word is. -/
theorem quoted_munch {header} (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b)
    (quoteByte : UInt8) (quoteChar : Char) (hqc : Char.ofUInt8 quoteByte = quoteChar)
    (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = quoteByte) (ha' : Plain.isPlain (byte c hlt))
    (hd : (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha'))).pos.toNat < s.bytes.size)
    (he : byte _ hd = quoteByte) (he' : Plain.isPlain (byte _ hd))
    (hL : ∀ w, (∀ y ∈ w, ∃ b, q b ∧ y = Char.ofUInt8 b) →
      (skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha'))).pos.toNat =
        (c.ascii hlt (Plain.lt_of_plain _ ha')).pos.toNat + w.length →
      PreprocessingToken header (quoteChar :: (w ++ [quoteChar])) ∧
      ∀ d x, ¬PreprocessingToken header (quoteChar :: (w ++ [quoteChar]) ++ d :: x)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor ((skip q hq (c.ascii hlt (Plain.lt_of_plain _ ha'))).ascii hd
        (Plain.lt_of_plain _ he'))))) :=
  match skip_spec q hq (c.ascii hlt (Plain.lt_of_plain _ ha')) with
  | ⟨w, hs, hw⟩ => match hL w hw hs.pos_eq with
    | ⟨hmem, hstop⟩ => munch_of_longest
        ((((Span.step c hlt ha').trans hs).trans (Span.step _ hd he')).cast
          ((congrArg (fun x => x :: (w ++ [Char.ofUInt8 (byte _ hd)]))
              (Plain.char_of_eq ha hqc)).trans
            (congrArg (fun y => quoteChar :: (w ++ [y])) (Plain.char_of_eq he hqc))))
        hmem hstop

/-- A punctuator's first byte is the longest preprocessing token, if no punctuator goes on with the
byte after it. -/
theorem punct1_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isPunct (byte c hlt))
    (hstop : let c₁ := c.ascii hlt (Plain.lt_of_plain _ (Plain.plain_of_punct _ ha))
      ¬c₁.pos < s.usize ∨ ∃ hd : c₁.pos.toNat < s.bytes.size,
        Plain.isPlain (byte _ hd) && !Plain.isPunctCont (byte _ hd)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (c.ascii hlt (Plain.lt_of_plain _ (Plain.plain_of_punct _ ha)))))) :=
  have fa := Plain.punct _ ha
  munch_of_stop (Span.step c hlt (Plain.plain_of_punct _ ha))
    (.punctuator _ (Punctuator.single fa.1.1))
    (hstop.imp id fun ⟨hd, hb⟩ =>
      let ⟨hbp, hnc⟩ := Bool.and_eq_true_iff.mp hb
      ⟨hd, hbp, fun _ hx => match List.mem_map.mp (PreprocessingToken.punctuator_of fa.1 hx) with
        | ⟨p, hp_in, hp_eq⟩ => Eq.subst (motive := (·[1]? ≠ some _)) hp_eq
            (Plain.punct_not_cont _ hbp hnc p hp_in) rfl⟩)

/-- A punctuator of two bytes that no punctuator continues is the longest preprocessing token. -/
theorem punct2_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isPunct (byte c hlt))
    (h1 :
      (c.ascii hlt (Plain.lt_of_plain _ (Plain.plain_of_punct _ ha))).pos.toNat < s.bytes.size)
    (h2 : Plain.isPunct2Max (byte c hlt) (byte _ h1)) :
    let c₁ := c.ascii hlt (Plain.lt_of_plain _ (Plain.plain_of_punct _ ha))
    let c₂ := c₁.ascii h1 (Plain.lt_of_plain _ (Plain.punct2Max_spec h2).1)
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor c₂))) :=
  match Plain.punct2Max_spec h2 with
  | ⟨hbp, hpu, hlen⟩ => munch_of_longest (Span.step₂ c hlt (Plain.plain_of_punct _ ha) h1 hbp)
      (.punctuator _ hpu) fun _ _ hx =>
        match List.mem_map.mp (PreprocessingToken.punctuator_of (Plain.punct _ ha).1 hx) with
        | ⟨p, hp_in, hp_eq⟩ => absurd ((congrArg List.length hp_eq).symm.trans
            (hlen p hp_in (congrArg (·[0]?) hp_eq) (congrArg (·[1]?) hp_eq))) (by simp)

/-- **A line comment of plain bytes** is the longest line comment, if a new-line or the end comes
after it. -/
theorem lineComment_munch (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = 0x2F) (ha' : Plain.isPlain (byte c hlt))
    (h1 : (c.ascii hlt (Plain.lt_of_plain _ ha')).pos.toNat < s.bytes.size)
    (hb : byte _ h1 = 0x2F) (hb' : Plain.isPlain (byte _ h1))
    (hstop :
      let d := skip Plain.isLineChar (fun b h => (Plain.lineChar b h).1)
        ((c.ascii hlt (Plain.lt_of_plain _ ha')).ascii h1 (Plain.lt_of_plain _ hb'))
      ¬d.pos < s.usize ∨ ∃ hd : d.pos.toNat < s.bytes.size, (byte d hd == 0x0A) = true) :
    let d := skip Plain.isLineChar (fun b h => (Plain.lineChar b h).1)
      ((c.ascii hlt (Plain.lt_of_plain _ ha')).ascii h1 (Plain.lt_of_plain _ hb'))
    MaxMunch LineComment (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  match skip_spec Plain.isLineChar (fun b h => (Plain.lineChar b h).1)
      ((c.ascii hlt (Plain.lt_of_plain _ ha')).ascii h1 (Plain.lt_of_plain _ hb')) with
  | ⟨w, hs, hw⟩ =>
    munch_of_stop ((Span.ofEq₂ c hlt ha' h1 hb' (x := '/') (y := '/') ha hb).trans hs)
      ⟨w, rfl, fun y hy => match y, hw y hy with | _, ⟨b, hb, rfl⟩ => (Plain.lineChar b hb).2⟩
      (hstop.imp id fun ⟨hd, hnl⟩ =>
        ⟨hd, Plain.plain_of_eq (beq_iff_eq.mp hnl), fun _ ⟨_, hv, hno⟩ =>
          hno '\n' (Eq.subst (motive := ('\n' ∈ ·)) (List.cons.inj (List.cons.inj hv).2).2
            (List.mem_append_right _ (Eq.subst (motive := fun x => '\n' ∈ x :: _)
              (Plain.char_of_eq (x := '\n') (beq_iff_eq.mp hnl)).symm (.head _)))) rfl⟩)

/-- `.` is the longest preprocessing token, if the byte after it is plain, no digit and no `.`, or
the end. -/
theorem dot_munch {header} (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = 0x2E) (ha' : Plain.isPlain (byte c hlt))
    (hstop : let c₁ := c.ascii hlt (Plain.lt_of_plain _ ha')
      ¬c₁.pos < s.usize ∨ ∃ h1 : c₁.pos.toNat < s.bytes.size,
        Plain.isPlain (byte _ h1) && !Plain.isDigit (byte _ h1) && byte _ h1 != 0x2E) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (c.ascii hlt (Plain.lt_of_plain _ ha'))))) :=
  munch_of_stop (Span.ofEq c hlt ha' (x := '.') ha) (.punctuator _ (Punctuator.single (by decide)))
    (hstop.imp id fun ⟨h1, hcond⟩ =>
      match Bool.and_eq_true_iff.mp hcond with
      | ⟨h12, hne⟩ => match Bool.and_eq_true_iff.mp h12 with
        | ⟨hbp, hnd⟩ => match Plain.dot_not_digit _ hbp hnd hne with
          | ⟨hd, hne'⟩ => ⟨h1, hbp, fun _ hx => PreprocessingToken.dot_stop hd hne' hx⟩)

/-- Without header names, `<` is the longest preprocessing token if no punctuator goes on with the
byte after it. -/
theorem lt1_munch (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = 0x3C) (ha' : Plain.isPlain (byte c hlt))
    (hstop : let c₁ := c.ascii hlt (Plain.lt_of_plain _ ha')
      ¬c₁.pos < s.usize ∨ ∃ h1 : c₁.pos.toNat < s.bytes.size,
        Plain.isPlain (byte _ h1) && byte _ h1 != 0x3D && byte _ h1 != 0x3C &&
          byte _ h1 != 0x3A && byte _ h1 != 0x25) :
    MaxMunch (PreprocessingToken false) (toList (ofCursor c))
      (some (toList (ofCursor (c.ascii hlt (Plain.lt_of_plain _ ha'))))) :=
  munch_of_stop (Span.ofEq c hlt ha' (x := '<') ha) (.punctuator _ (Punctuator.single (by decide)))
    (hstop.imp id fun ⟨h1, hcond⟩ =>
      ⟨h1, by simp_all, fun _ hx => match List.mem_map.mp (PreprocessingToken.lt_punctuator hx) with
        | ⟨p, hp_in, hp_eq⟩ =>
          Plain.lt1_stop _ hcond p hp_in (congrArg (·[0]?) hp_eq) (congrArg (·[1]?) hp_eq)⟩)

/-- Without header names, `<=` is the longest preprocessing token. -/
theorem ltEq_munch (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = 0x3C) (ha' : Plain.isPlain (byte c hlt))
    (h1 : (c.ascii hlt (Plain.lt_of_plain _ ha')).pos.toNat < s.bytes.size)
    (hb : byte _ h1 = 0x3D) (hb' : Plain.isPlain (byte _ h1)) :
    MaxMunch (PreprocessingToken false) (toList (ofCursor c))
      (some (toList (ofCursor ((c.ascii hlt (Plain.lt_of_plain _ ha')).ascii h1
        (Plain.lt_of_plain _ hb'))))) :=
  munch_of_longest (Span.ofEq₂ c hlt ha' h1 hb' (x := '<') (y := '=') ha hb)
    (.punctuator _ Plain.lt_eq_max.1) fun _ _ hx =>
      match List.mem_map.mp (PreprocessingToken.lt_punctuator hx) with
      | ⟨p, hp_in, hp_eq⟩ => absurd ((congrArg List.length hp_eq).symm.trans
          (Plain.lt_eq_max.2 p hp_in (congrArg (·[0]?) hp_eq) (congrArg (·[1]?) hp_eq))) (by simp)

/-- Without header names, `<<` is the longest preprocessing token if the byte after it is plain and
not `=`, or the end. -/
theorem ltLt_munch (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : byte c hlt = 0x3C) (ha' : Plain.isPlain (byte c hlt))
    (h1 : (c.ascii hlt (Plain.lt_of_plain _ ha')).pos.toNat < s.bytes.size)
    (hb : byte _ h1 = 0x3C) (hb' : Plain.isPlain (byte _ h1))
    (hstop :
      let c₂ := (c.ascii hlt (Plain.lt_of_plain _ ha')).ascii h1 (Plain.lt_of_plain _ hb')
      ¬c₂.pos < s.usize ∨
        ∃ h2 : c₂.pos.toNat < s.bytes.size, Plain.isPlain (byte _ h2) && byte _ h2 != 0x3D) :
    MaxMunch (PreprocessingToken false) (toList (ofCursor c))
      (some (toList (ofCursor ((c.ascii hlt (Plain.lt_of_plain _ ha')).ascii h1
        (Plain.lt_of_plain _ hb'))))) :=
  munch_of_stop (Span.ofEq₂ c hlt ha' h1 hb' (x := '<') (y := '<') ha hb)
    (.punctuator _ Plain.lt_lt_punct)
    (hstop.imp id fun ⟨h2, hcond⟩ =>
      ⟨h2, by simp_all, fun _ hx => match List.mem_map.mp (PreprocessingToken.lt_punctuator hx) with
        | ⟨p, hp_in, hp_eq⟩ => Plain.lt_lt_stop _ hcond p hp_in (congrArg (·[0]?) hp_eq)
            (congrArg (·[1]?) hp_eq) (congrArg (·[2]?) hp_eq)⟩)

/-! ### Block comments -/

/-- A block comment of plain bytes, from after its `/*` to after the first `*/`; `star` says
whether the byte before `c` was `*`. None at a byte that is not plain, or at the end. -/
def skipBlock (star : Bool) (c : Utf8.Cursor s) : Option (Utf8.Cursor s) :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    let b := s.bytes.uget c.pos hlt
    if hp : Plain.isPlain b then
      let c' := c.ascii hlt (Plain.lt_of_plain _ hp)
      if star && b == 0x2F then some c'
      else skipBlock (b == 0x2A) c'
    else none
  else none
termination_by s.bytes.size - c.pos.toNat
decreasing_by exact Nat.sub_lt_of_eq_add hlt Nat.one_pos (pos_ascii c hlt _)

/-- What `skipBlock` read is a span, and it stops where `BlockComment.afterClose` does. -/
theorem skipBlock_spec (star : Bool) (c : Utf8.Cursor s) {d : Utf8.Cursor s}
    (h : skipBlock star c = some d) :
    (∃ w : List Char, Span c d w) ∧
    BlockComment.afterClose ((if star then ['*'] else []) ++ toList (ofCursor c)) =
      some (toList (ofCursor d)) :=
  skipBlock.induct_unfolding (motive := fun star c r => ∀ {d}, r = some d →
      (∃ w : List Char, Span c d w) ∧
      BlockComment.afterClose ((if star then ['*'] else []) ++ toList (ofCursor c)) =
        some (toList (ofCursor d)))
    (fun star c _ hlt hp hclose {_} hd => match star, hclose with
      | true, hclose =>
        Eq.subst
          (motive := fun d => (∃ w : List Char, Span c d w) ∧ _ = some (toList (ofCursor d)))
          (Option.some.inj hd)
          ⟨⟨_, Span.step c hlt hp⟩,
            Eq.subst
              (motive := fun l => BlockComment.afterClose ('*' :: l) = some (toList (ofCursor _)))
              (toList_plain c hlt hp).symm
              (Eq.subst (motive := fun x => BlockComment.afterClose ('*' :: x :: _) = _)
                (Plain.char_of_eq (x := '/') (beq_iff_eq.mp hclose)).symm rfl)⟩
      | false, h => nomatch h)
    (fun star c _ hlt hp hnot ih {_} hd =>
      match ih hd, Plain.beq_star_slash (s.bytes.uget c.pos hlt) with
      | ⟨⟨_, hs⟩, hac⟩, ⟨hstar, hslash⟩ => ⟨⟨_, (Span.step c hlt hp).trans hs⟩,
          Eq.subst
            (motive := fun l => BlockComment.afterClose ((if star then ['*'] else []) ++ l) = _)
            (toList_plain c hlt hp).symm
            ((BlockComment.afterClose_step
                (Eq.subst (motive := fun x => ¬(star && x) = true) hslash.symm hnot)).trans
              (Eq.subst
                (motive := fun x => BlockComment.afterClose ((if x then ['*'] else []) ++ _) = _)
                hstar.symm hac))⟩)
    (fun _ _ _ _ _ {_} hd => nomatch hd) (fun _ _ _ {_} hd => nomatch hd) star c h

/-! ### Comments and preprocessing tokens, by their first byte -/

/-- A preprocessing token found at a plain byte that starts no comment and no literal is
`element?`. -/
@[inline]
def mkPP {header} (p : Phase2 s) (hlt : p.inner.inner.pos.toNat < s.bytes.size)
    (hp : Plain.isPlain (byte p.inner.inner hlt))
    (hne : Char.ofUInt8 (byte p.inner.inner hlt) ≠ '/' ∧
      Char.ofUInt8 (byte p.inner.inner hlt) ≠ '\'' ∧ Char.ofUInt8 (byte p.inner.inner hlt) ≠ '"')
    (t : Lexeme (PreprocessingToken header) p) : {x // element? header p = x} :=
  ⟨some (.ppToken t), element?_of_ppToken t (toList_plain p.inner.inner hlt hp) hne⟩

/-- The comment or preprocessing token at `p`, each branch with its proof that it is `element?`:
comments, identifiers, numbers, literals and punctuators of plain bytes are read here, by their
first byte, and the rest by the verified lexers.
The type is the specification: `{x // element? header p = x}` has one inhabitant.

Every branch ends in `k`, given the branch's `Route` and its result: a tracepoint. `elementSub`
passes `fun _ x => x`, and specializing `elementSubK` to it erases the routes, so the program runs
the same code as without them; `c17bench profile` passes a `k` that keeps the route. -/
@[specialize]
def elementSubK {α : Type} (header : Bool) (p : Phase2 s)
    (k : Route → {x // element? header p = x} → α) : α :=
  let c := p.inner.inner
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    let a := s.bytes.uget c.pos hlt
    -- An identifier: a nondigit, then letters, digits and `_`, up to `identStop`.
    if ha : Plain.isNondigit a then
      have fa := Plain.nondigit _ ha; have hp := (Plain.ident_of_nondigit _ ha).2
      let d := skip Plain.isIdent Plain.plain_of_ident (c.ascii hlt (Plain.lt_of_plain _ hp))
      withStop d Plain.identStop
        (fun hs => k .ident $ mkPP p hlt hp fa.2 (lexemeSpan p d (d.pos - c.pos).toNat
          (span_step_skip _ _ c hlt hp) (ident_munch c hlt ha hs)))
        (fun _ => k .identModel ⟨element? header p, rfl⟩)
    -- A preprocessing number: a digit, then letters, digits, `_` and `.`, up to `numberStop`.
    else if ha : Plain.isDigit a then
      have fa := Plain.digit _ ha; have hp := Plain.number_of_digit _ ha
      let d := skip Plain.isNumber Plain.plain_of_number (c.ascii hlt (Plain.lt_of_plain _ hp))
      withStop d Plain.numberStop
        (fun hs => k .number $ mkPP p hlt hp fa.2 (lexemeSpan p d (d.pos - c.pos).toNat
          (span_step_skip _ _ c hlt hp) (number_munch c hlt ha hs)))
        (fun _ => k .numberModel ⟨element? header p, rfl⟩)
    -- A string literal, to the next `"`.
    else if ha : a = 0x22 then
      have hp : Plain.isPlain a := Plain.plain_of_eq ha
      let d :=
        skip Plain.isSChar (fun b h => (Plain.schar b h).1) (c.ascii hlt (Plain.lt_of_plain _ hp))
      if hd : d.pos < s.usize then
        have hdlt := d.lt_of_lt_usize hd
        if he : s.bytes.uget d.pos hdlt = 0x22 then
          have he' : Plain.isPlain (s.bytes.uget d.pos hdlt) := Plain.plain_of_eq he
          have hq := span_quoted Plain.isSChar (fun b h => (Plain.schar b h).1) c hlt hp hdlt he'
          let d' := d.ascii hdlt (Plain.lt_of_plain _ he')
          let t := lexemeSpan p d' (d'.pos - c.pos).toNat hq.1 $
            quoted_munch _ _ 0x22 '"' (by decide) c hlt ha hp hdlt he he' fun w hw _ =>
              have hw' : ∀ y ∈ w, y ≠ '"' ∧ y ≠ '\\' ∧ y ≠ '\n' := fun y hy =>
                match y, hw y hy with | _, ⟨b, hb, rfl⟩ => (Plain.schar b hb).2
              ⟨.string_literal _ (StringLiteral.of_chars hw'),
                fun _ _ => PreprocessingToken.string_stop hw'⟩
          k .string ⟨some (.ppToken t), element?_of_ppToken_long t (toList_plain c hlt hp)
            (Eq.subst (motive := fun b => Char.ofUInt8 b ≠ '/') ha.symm (by decide)) hq.2⟩
        else k .stringModel ⟨element? header p, rfl⟩
      else k .stringModel ⟨element? header p, rfl⟩
    -- A character constant, to the next `'`, not right after the first.
    else if ha : a = 0x27 then
      have hp : Plain.isPlain a := Plain.plain_of_eq ha
      let c₁ := c.ascii hlt (Plain.lt_of_plain _ hp)
      let d := skip Plain.isCChar (fun b h => (Plain.cchar b h).1) c₁
      if hd : d.pos < s.usize then
        have hdlt := d.lt_of_lt_usize hd
        if he : s.bytes.uget d.pos hdlt = 0x27 ∧ d.pos ≠ c₁.pos then
          have he' : Plain.isPlain (s.bytes.uget d.pos hdlt) := Plain.plain_of_eq he.1
          have hq := span_quoted Plain.isCChar (fun b h => (Plain.cchar b h).1) c hlt hp hdlt he'
          let d' := d.ascii hdlt (Plain.lt_of_plain _ he')
          let t := lexemeSpan p d' (d'.pos - c.pos).toNat hq.1 $
            quoted_munch _ _ 0x27 '\'' (by decide) c hlt ha hp hdlt he.1 he' fun w hw hpos =>
              have hw' : ∀ y ∈ w, y ≠ '\'' ∧ y ≠ '\\' ∧ y ≠ '\n' := fun y hy =>
                match y, hw y hy with | _, ⟨b, hb, rfl⟩ => (Plain.cchar b hb).2
              have hne : w ≠ [] := fun h =>
                he.2 (USize.toNat_inj.mp (hpos.trans (congrArg (fun l => _ + List.length l) h)))
              ⟨.character_constant _ (CharacterConstant.of_chars hw' hne),
                fun _ _ => PreprocessingToken.char_stop hw'⟩
          k .char ⟨some (.ppToken t), element?_of_ppToken_long t (toList_plain c hlt hp)
            (Eq.subst (motive := fun b => Char.ofUInt8 b ≠ '/') ha.symm (by decide)) hq.2⟩
        else k .charModel ⟨element? header p, rfl⟩
      else k .charModel ⟨element? header p, rfl⟩
    -- A punctuator that no punctuator continues.
    else if hs : Plain.isSolo a then
      have hp := Plain.plain_of_punct _ (Plain.solo _ hs).1
      have fa := Plain.punct _ (Plain.solo _ hs).1
      k .solo $ mkPP p hlt hp fa.2 (lexemeSpan p (c.ascii hlt (Plain.lt_of_plain _ hp)) 1
        ⟨_, Span.step c hlt hp, rfl⟩ (solo_munch c hlt hs))
    -- Another punctuator: one byte, two, or else the trie.
    else if ha : Plain.isPunct a then
      have fa := Plain.punct _ ha; have hp := Plain.plain_of_punct _ ha
      let c₁ := c.ascii hlt (Plain.lt_of_plain _ hp)
      if h1 : c₁.pos < s.usize then
        have h1lt := c₁.lt_of_lt_usize h1; let b := s.bytes.uget c₁.pos h1lt
        if hb : Plain.isPlain b && !Plain.isPunctCont b then
          k .punct1 $ mkPP p hlt hp fa.2 (lexemeSpan p c₁ 1 ⟨_, Span.step c hlt hp, rfl⟩
            (punct1_munch c hlt ha (.inr ⟨h1lt, hb⟩)))
        else if h2 : Plain.isPunct2Max a b then
          have hbp := (Plain.punct2Max_spec h2).1
          let c₂ := c₁.ascii h1lt (Plain.lt_of_plain _ hbp)
          k .punct2 $ mkPP p hlt hp fa.2 (lexemeSpan p c₂ 2
            ⟨_, (Span.step c hlt hp).trans (Span.step c₁ h1lt hbp), rfl⟩
            (punct2_munch c hlt ha h1lt h2))
        else match Lexer.punctuator.lexeme? p with
          | some t => k .punctTrie $ mkPP p hlt hp fa.2 ⟨t.toPos, punct_munch c hlt ha t⟩
          | none => k .punctModel ⟨element? header p, rfl⟩
      else k .punct1 $ mkPP p hlt hp fa.2 (lexemeSpan p c₁ 1 ⟨_, Span.step c hlt hp, rfl⟩
        (punct1_munch c hlt ha (.inl h1)))
    -- `/`: a line comment, a block comment, or else the verified lexers.
    else if ha : a = 0x2F then
      have hp : Plain.isPlain a := Plain.plain_of_eq ha
      let c₁ := c.ascii hlt (Plain.lt_of_plain _ hp)
      if h1 : c₁.pos < s.usize then
        have h1lt := c₁.lt_of_lt_usize h1
        if hb : s.bytes.uget c₁.pos h1lt = 0x2F then
          have hb' : Plain.isPlain (s.bytes.uget c₁.pos h1lt) := Plain.plain_of_eq hb
          let c₂ := c₁.ascii h1lt (Plain.lt_of_plain _ hb')
          let d := skip Plain.isLineChar (fun b h => (Plain.lineChar b h).1) c₂
          have hll : toList p = '/' :: '/' :: toList (ofCursor c₂) :=
            (Span.ofEq₂ c hlt hp h1lt hb' (x := '/') (y := '/') ha hb).toList_eq
          have hoff : ∃ w, Span c d w ∧ (d.pos - c.pos).toNat = w.length :=
            match skip_spec Plain.isLineChar (fun b h => (Plain.lineChar b h).1) c₂ with
            | ⟨_, hs, _⟩ =>
              let hs' := (Span.step₂ c hlt hp h1lt hb').trans hs
              ⟨_, hs', hs'.toOffset⟩
          withStop d (· == 0x0A)
            (fun hs =>
              let t := lexemeSpan p d (d.pos - c.pos).toNat hoff
                (lineComment_munch c hlt ha hp h1lt hb hb' hs)
              k .lineComment ⟨some (.lineComment t), element?_of_lineComment t hll⟩)
            (fun _ => k .lineCommentModel ⟨element? header p, rfl⟩)
        else if hb : s.bytes.uget c₁.pos h1lt = 0x2A then
          have hb' : Plain.isPlain (s.bytes.uget c₁.pos h1lt) := Plain.plain_of_eq hb
          let c₂ := c₁.ascii h1lt (Plain.lt_of_plain _ hb')
          match hd : skipBlock false c₂ with
          | some d =>
            have hbc : toList p = '/' :: '*' :: toList (ofCursor c₂) :=
              (Span.ofEq₂ c hlt hp h1lt hb' (x := '/') (y := '*') ha hb).toList_eq
            have hspec := skipBlock_spec false c₂ hd
            have hoff : ∃ w, Span c d w ∧ (d.pos - c.pos).toNat = w.length :=
              match hspec.1 with
              | ⟨_, hsp⟩ =>
                let hsp' := (Span.step₂ c hlt hp h1lt hb').trans hsp
                ⟨_, hsp', hsp'.toOffset⟩
            have hm : MaxMunch BlockComment (toList p) (some (toList (ofCursor d))) :=
              Eq.subst (motive := fun l => MaxMunch BlockComment l _) hbc.symm
                (Eq.subst (motive := MaxMunch BlockComment _) hspec.2
                  (BlockComment.munch_afterClose (toList (ofCursor c₂))))
            let t := lexemeSpan p d (d.pos - c.pos).toNat hoff hm
            k .blockComment ⟨some (.blockComment t), element?_of_blockComment t hbc⟩
          | none => k .blockCommentModel ⟨element? header p, rfl⟩
        else k .slashModel ⟨element? header p, rfl⟩
      else k .slashModel ⟨element? header p, rfl⟩
    -- `.` alone; `.` before a digit or `.` goes to the verified lexers.
    else if ha : a = 0x2E then
      have hp : Plain.isPlain a := Plain.plain_of_eq ha
      have hne : Char.ofUInt8 a ≠ '/' ∧ Char.ofUInt8 a ≠ '\'' ∧ Char.ofUInt8 a ≠ '"' :=
        Eq.subst (motive := fun b => Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧
          Char.ofUInt8 b ≠ '"') ha.symm (by decide)
      let c₁ := c.ascii hlt (Plain.lt_of_plain _ hp)
      withStop c₁ (fun b => Plain.isPlain b && !Plain.isDigit b && b != 0x2E)
        (fun hs => k .dot $ mkPP p hlt hp hne
          (lexemeSpan p c₁ 1 ⟨_, Span.step c hlt hp, rfl⟩ (dot_munch c hlt ha hp hs)))
        (fun _ => k .dotModel ⟨element? header p, rfl⟩)
    -- `<`, `<=`, `<<`, where no header name can start.
    else if ha : !header && a == 0x3C then
      match header, ha with
      | false, ha =>
      have ha' : a = 0x3C := eq_of_beq ha
      have hp : Plain.isPlain a := Plain.plain_of_eq ha'
      have hne : Char.ofUInt8 a ≠ '/' ∧ Char.ofUInt8 a ≠ '\'' ∧ Char.ofUInt8 a ≠ '"' :=
        Eq.subst (motive := fun b => Char.ofUInt8 b ≠ '/' ∧ Char.ofUInt8 b ≠ '\'' ∧
          Char.ofUInt8 b ≠ '"') ha'.symm (by decide)
      let c₁ := c.ascii hlt (Plain.lt_of_plain _ hp)
      if h1 : c₁.pos < s.usize then
        have h1lt := c₁.lt_of_lt_usize h1; let b := s.bytes.uget c₁.pos h1lt
        if hb : b = 0x3D then
          have hb' : Plain.isPlain b := Plain.plain_of_eq hb
          let c₂ := c₁.ascii h1lt (Plain.lt_of_plain _ hb')
          k .lt $ mkPP p hlt hp hne (lexemeSpan p c₂ 2
            ⟨_, (Span.step c hlt hp).trans (Span.step c₁ h1lt hb'), rfl⟩
            (ltEq_munch c hlt ha' hp h1lt hb hb'))
        else if hb : b = 0x3C then
          have hb' : Plain.isPlain b := Plain.plain_of_eq hb
          let c₂ := c₁.ascii h1lt (Plain.lt_of_plain _ hb')
          withStop c₂ (fun b2 => Plain.isPlain b2 && b2 != 0x3D)
            (fun hs => k .lt $ mkPP p hlt hp hne (lexemeSpan p c₂ 2
              ⟨_, (Span.step c hlt hp).trans (Span.step c₁ h1lt hb'), rfl⟩
              (ltLt_munch c hlt ha' hp h1lt hb hb' hs)))
            (fun _ => k .ltModel ⟨element? false p, rfl⟩)
        else if hb : Plain.isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25 then
          k .lt $ mkPP p hlt hp hne (lexemeSpan p c₁ 1 ⟨_, Span.step c hlt hp, rfl⟩
            (lt1_munch c hlt ha' hp (.inr ⟨h1lt, hb⟩)))
        else k .ltModel ⟨element? false p, rfl⟩
      else k .lt $ mkPP p hlt hp hne (lexemeSpan p c₁ 1 ⟨_, Span.step c hlt hp, rfl⟩
        (lt1_munch c hlt ha' hp (.inl h1)))
    else k .model ⟨element? header p, rfl⟩
  else k .model ⟨element? header p, rfl⟩

/-- `elementSubK` without its tracepoints: what runs for `element?`. -/
def elementSub (header : Bool) (p : Phase2 s) : {x // element? header p = x} :=
  elementSubK header p fun _ x => x

/-- What runs for `element?`. -/
@[inline]
def elementFast? (header : Bool) (p : Phase2 s) : Option (Element header p) :=
  (elementSub header p).val

/-- **The white space at a position is unique**, so any code for it is the specification. -/
@[csimp]
theorem space_eq_spaceFast : @space = @spaceFast :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

/-- **Each branch of `elementSub` carries its proof.** -/
@[csimp]
theorem element?_eq_elementFast? : @element? = @elementFast? :=
  funext fun _ => funext fun header => funext fun p => (elementSub header p).property

/-- Phase 3 over phases 1 and 2 is the specification, which runs as the fast path. -/
instance : Phase3 (Phase2 s) where
  space := space
  element? := element?
  element?_eq _ _ := rfl

end FiniteStream.Phase2
