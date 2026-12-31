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

/-- The cursor past a plain byte. -/
abbrev past (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : Plain.isPlain (byte c h)) : Utf8.Cursor s :=
  c.ascii h (Plain.lt_of_plain _ hb)

/-- **Over a plain byte, phases 1 and 2 yield the byte and move one byte on.** -/
theorem next?_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : Plain.isPlain (byte c h)) :
    next? (ofCursor c) = some (Char.ofUInt8 (byte c h), ofCursor (past c h hb)) :=
  let ⟨hq, hs⟩ := Plain.plain_ne _ hb
  Splices.next?_of_ne (Trigraphs.next?_of_ne (c.next?_ascii h (Plain.lt_of_plain _ hb)) hq) hs

theorem toList_plain (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : Plain.isPlain (byte c h)) :
    toList (ofCursor c) = Char.ofUInt8 (byte c h) :: toList (ofCursor (past c h hb)) :=
  toList_of_next? (next?_plain c h hb)

/-- At the end of the bytes, the stream is empty. -/
theorem toList_end (c : Utf8.Cursor s) (h : ¬c.pos < s.usize) : toList (ofCursor c) = [] :=
  next?_eq_none.mp $ Splices.next?_of_none $ Trigraphs.next?_of_none $
    show Utf8.Cursor.next? c = none from dite_eq_right h

theorem pos_ascii (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb) :
    (c.ascii h hb).pos.toNat = c.pos.toNat + 1 := Utf8.toNat_succ_of_lt s.small h

/-! ### Spans of plain bytes -/

/-- From cursor `c` to cursor `d`, the stream reads `w`, one character per byte. -/
structure Span (c d : Utf8.Cursor s) (w : List Char) : Prop where
  toList_eq : toList (ofCursor c) = w ++ toList (ofCursor d)
  drop_eq : drop (ofCursor c) w.length = ofCursor d
  pos_eq : d.pos.toNat = c.pos.toNat + w.length

namespace Span

variable {c d e : Utf8.Cursor s} {w w₁ w₂ : List Char}

theorem refl (c : Utf8.Cursor s) : Span c c [] := ⟨rfl, rfl, rfl⟩

/-- One plain byte. -/
theorem step (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : Plain.isPlain (byte c h)) :
    Span c (past c h hb) [Char.ofUInt8 (byte c h)] where
  toList_eq := toList_plain c h hb
  drop_eq := drop_succ_of_next? (next?_plain c h hb) 0
  pos_eq := pos_ascii c h _

theorem trans (h₁ : Span c d w₁) (h₂ : Span d e w₂) : Span c e (w₁ ++ w₂) where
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
theorem step₂ (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : Plain.isPlain (byte c h))
    (h₁ : (past c h hb).pos.toNat < s.bytes.size) (hb₁ : Plain.isPlain (byte _ h₁)) :
    Span c (past (past c h hb) h₁ hb₁) [Char.ofUInt8 (byte c h), Char.ofUInt8 (byte _ h₁)] :=
  (step c h hb).trans (step _ h₁ hb₁)

/-- Two plain bytes, by their values. -/
theorem ofEq₂ (c : Utf8.Cursor s) (h : c.pos.toNat < s.bytes.size) (hb : Plain.isPlain (byte c h))
    (h₁ : (past c h hb).pos.toNat < s.bytes.size) (hb₁ : Plain.isPlain (byte _ h₁)) {a b : UInt8} {x y : Char}
    (ha : byte c h = a) (hb' : byte _ h₁ = b)
    (hx : Char.ofUInt8 a = x := by decide) (hy : Char.ofUInt8 b = y := by decide) :
    Span c (past (past c h hb) h₁ hb₁) [x, y] :=
  Plain.char_of_eq ha hx ▸ Plain.char_of_eq hb' hy ▸ step₂ c h hb h₁ hb₁

/-- A span's length, as the distance between its cursors. -/
theorem toOffset (h : Span c d w) : (d.pos - c.pos).toNat = w.length :=
  have e := h.pos_eq
  (USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))).trans (by omega)

end Span

/-- The lexeme at `p` that ends at `d`, `n` characters on. -/
@[inline]
def lexemeSpan {L : List Char → Prop} (p : Phase2 s) (d : Utf8.Cursor s) (n : Nat)
    (h : ∃ w : List Char, Span p.inner.inner d w ∧ n = w.length)
    (hm : MaxMunch L (toList p) (some (toList (ofCursor d)))) : Lexeme L p where
  after := ofCursor d
  offset := n
  offset_le := match h with | ⟨_, hs, hn⟩ => by simp [hn, hs.toList_eq]
  drop_offset := match h with | ⟨_, hs, hn⟩ => by simp [hn, hs.toList_eq]
  after_eq := match n, h with | _, ⟨_, hs, rfl⟩ => hs.drop_eq
  longest := hm

/-- `d` is the end, or at a byte that satisfies `P`. -/
abbrev Stop (d : Utf8.Cursor s) (P : UInt8 → Prop) : Prop :=
  ¬d.pos < s.usize ∨ ∃ hd : d.pos.toNat < s.bytes.size, P (byte d hd)

/-- A word of `L` read from `c` to `d` is the longest, if `d` is the end, or a plain byte through
which no word of `L` goes on. -/
theorem munch_of_stop {L : List Char → Prop} {c d : Utf8.Cursor s} {w : List Char} (hs : Span c d w) (hw : L w)
    (h : Stop d fun b => Plain.isPlain b ∧ ∀ x, ¬L (w ++ Char.ofUInt8 b :: x)) :
    MaxMunch L (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  hs.toList_eq ▸ match h with
  | .inl h => toList_end d h ▸ w.append_nil.symm ▸ .whole hw
  | .inr ⟨hd, hb, h⟩ => toList_plain d hd hb ▸ .of_stop hw h

/-- `ok` if `d` is the end or at a byte that satisfies `P`, else `fail`. -/
@[inline]
def withStop {α : Type} (d : Utf8.Cursor s) (P : UInt8 → Bool) (ok : Stop d (P ·) → α) (fail : Unit → α) : α :=
  if hd : d.pos < s.usize then
    have hdlt := d.lt_of_lt_usize hd
    if he : P (s.bytes.uget d.pos hdlt) then ok (.inr ⟨hdlt, he⟩) else fail ()
  else ok (.inl hd)

/-! ### Runs of plain bytes -/

/-- Skip the bytes from `c` on that satisfy `q`, all plain. -/
@[specialize]
def skip (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) : Utf8.Cursor s :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    if hb : q (s.bytes.uget c.pos hlt) then skip q hq (past c hlt (hq _ hb)) else c
  else c
termination_by s.bytes.size - c.pos.toNat
decreasing_by exact Nat.sub_lt_of_eq_add hlt Nat.one_pos (pos_ascii c hlt _)

/-- What `skip` read: characters of bytes that satisfy `q`, one per byte. -/
theorem skip_spec (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) :
    ∃ w : List Char, Span c (skip q hq c) w ∧ ∀ x ∈ w, ∃ b, q b ∧ x = Char.ofUInt8 b :=
  skip.induct_unfolding q hq
    (fun c d => ∃ w : List Char, Span c d w ∧ ∀ x ∈ w, ∃ b, q b ∧ x = Char.ofUInt8 b)
    (fun c _ hlt hb ⟨w, hs, hw⟩ =>
      ⟨_ :: w, (Span.step c hlt (hq _ hb)).trans hs, List.forall_mem_cons.mpr ⟨⟨_, hb, rfl⟩, hw⟩⟩)
    (fun _ _ _ _ => ⟨[], .refl _, nofun⟩)
    (fun _ _ => ⟨[], .refl _, nofun⟩)
    c

/-- Where `skip` stops: at the end, or at a byte that does not satisfy `q`. -/
theorem skip_stop (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s) :
    ∀ h : (skip q hq c).pos.toNat < s.bytes.size, q (byte _ h) = false :=
  skip.induct_unfolding q hq (fun _ d => ∀ h : d.pos.toNat < s.bytes.size, q (byte d h) = false)
    (fun _ _ _ _ ih => ih)
    (fun _ _ _ hb _ => Bool.eq_false_iff.mpr hb)
    (fun _ h h' => nomatch h (s.lt_iff.mpr h'))
    c

/-- What a run read: its first byte, then `skip q`. -/
theorem span_step_skip (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt)) :
    let d := skip q hq (past c hlt ha)
    ∃ w : List Char, Span c d w ∧ (d.pos - c.pos).toNat = w.length :=
  let ⟨_, hs, _⟩ := skip_spec q hq (past c hlt ha)
  have hs := (Span.step c hlt ha).trans hs
  ⟨_, hs, hs.toOffset⟩

/-- What a literal of plain bytes read: its opening quote, `skip q`, then its closing quote; so at
least the two quotes. -/
theorem span_quoted (q : UInt8 → Bool) (hq : ∀ b, q b → Plain.isPlain b) (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.isPlain (byte c hlt))
    (hd : (skip q hq (past c hlt ha)).pos.toNat < s.bytes.size) (he : Plain.isPlain (byte _ hd)) :
    let d := past (skip q hq (past c hlt ha)) hd he
    (∃ w : List Char, Span c d w ∧ (d.pos - c.pos).toNat = w.length) ∧ (d.pos - c.pos).toNat ≠ 1 :=
  let ⟨_, hs, _⟩ := skip_spec q hq (past c hlt ha)
  have hs := ((Span.step c hlt ha).trans hs).trans (Span.step _ hd he)
  ⟨⟨_, hs, hs.toOffset⟩, fun e => absurd (hs.toOffset.symm.trans e) (by simp)⟩

/-! ### White space -/

/-- White space of plain bytes is the longest, if the byte after it is plain or the end. -/
theorem space_munch (c : Utf8.Cursor s) :
    let d := skip Plain.isSpace Plain.plain_of_space c
    Stop d (Plain.isPlain ·) → MaxMunch WhiteSpaces (toList (ofCursor c)) (some (toList (ofCursor d))) := fun h =>
  let ⟨w, hs, hw⟩ := skip_spec Plain.isSpace Plain.plain_of_space c
  have hw x (hx : x ∈ w) : WhiteSpace x :=
    let ⟨b, hb, e⟩ := hw x hx
    e ▸ (Plain.space_iff b (Plain.plain_of_space b hb)).mp hb
  munch_of_stop hs hw $
    h.imp_right fun ⟨hlt, hb⟩ => ⟨hlt, hb, fun _ hx => Bool.false_ne_true $
      (skip_stop Plain.isSpace Plain.plain_of_space c hlt).symm.trans $
      (Plain.space_iff _ hb).mpr $ hx _ $ List.mem_append_right w $ .head _⟩

/-- Which branch of the fast path returned: a reader that accepted its lexeme, or, `…Model`, the
verified lexers, after the reader gave up or when no reader starts with the byte (`model`). The
tracepoints of `spaceFastK` and `elementSubK` report it. -/
inductive Route where
  | space | spaceModel
  | ident | identModel | number | numberModel | string | stringModel | char | charModel
  | solo | punct1 | punct2 | punctModel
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
      (let ⟨w, hs, _⟩ := skip_spec Plain.isSpace Plain.plain_of_space c; ⟨w, hs, hs.toOffset⟩)
      (space_munch c h))
    (fun _ => k .spaceModel (space p))

/-- `spaceFastK` without its tracepoints. -/
@[inline]
def spaceFast (p : Phase2 s) : Lexeme WhiteSpaces p := spaceFastK p fun _ x => x

/-! ### Preprocessing tokens

Each reader follows the automaton (`Token.step`) through the characters of its bytes, to a state
that accepts and does not take what comes next: so what it read is the longest token
(`PreprocessingToken.stop`), but for header names, which start with `<` or `"`. -/

section
variable {header : Bool} {c d : Utf8.Cursor s} {w : List Char} {q : Token.State}

/-- **What the automaton read from `c` to `d` is the longest token**, if its state does not take the
byte at `d`. -/
theorem token_munch (hs : Span c d w) (hw : w.foldlM Token.step .start = some q) (hq : Token.accept q)
    (hh : header → ∀ c x, ¬HeaderName (w ++ c :: x))
    (h : Stop d fun b => Plain.isPlain b ∧ Token.step q (Char.ofUInt8 b) = none) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  munch_of_stop hs (.of_read hw hq) $
    h.imp_right fun ⟨hd, hb, hn⟩ => ⟨hd, hb, fun x => PreprocessingToken.stop hw hq hn (hh · _ x)⟩

/-- What the automaton read to `done` is the longest token, whatever comes next. -/
theorem done_munch (hs : Span c d w) (hw : w.foldlM Token.step .start = some .done)
    (hh : header → ∀ c x, ¬HeaderName (w ++ c :: x)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  hs.toList_eq ▸ .of_longest (.of_read hw rfl) fun c x => PreprocessingToken.stop hw rfl rfl (hh · c x)

/-- The states `qs` read what `skip` skips, if each takes each of its bytes to one of them. -/
theorem read_run {qs : List Token.State} {f : UInt8 → Bool}
    (h : ∀ b, f b → ∀ q ∈ qs, ∃ r ∈ qs, Token.step q (Char.ofUInt8 b) = some r) : ∀ {w : List Char} {q},
    q ∈ qs → (∀ y ∈ w, ∃ b, f b ∧ y = Char.ofUInt8 b) → ∃ r ∈ qs, w.foldlM Token.step q = some r
  | [], q, hq, _ => ⟨q, hq, rfl⟩
  | _ :: _, _, hq, hw =>
    let ⟨⟨b, hb, e⟩, hw⟩ := List.forall_mem_cons.mp hw
    let ⟨_, hr, e'⟩ := h b hb _ hq
    let ⟨r, hr, h⟩ := read_run h hr hw
    ⟨r, hr, Token.foldlM_cons (e ▸ e') h⟩

/-- **A run of plain bytes is the longest token**: its first byte leads to one of the states `qs`,
`skip f` keeps to them, and none takes a byte of `P` that `f` leaves. -/
theorem run_munch (qs : List Token.State) {f P : UInt8 → Bool} {hf} (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.Starts (byte c hlt))
    (h₀ : ∃ q ∈ qs, Token.step .start (Char.ofUInt8 (byte c hlt)) = some q)
    (h : ∀ b, f b → ∀ q ∈ qs, ∃ r ∈ qs, Token.step q (Char.ofUInt8 b) = some r)
    (h' : ∀ b, P b → f b = false → Plain.isPlain b ∧ ∀ q ∈ qs, Token.step q (Char.ofUInt8 b) = none)
    (hq : ∀ q ∈ qs, Token.accept q) :
    let d := skip f hf (past c hlt ha.left)
    Stop d (P ·) → MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) := fun hd =>
  let ⟨_, hs, hw⟩ := skip_spec f hf (past c hlt ha.left)
  let ⟨_, h₁, e₁⟩ := h₀
  let ⟨r, hr, e⟩ := read_run h h₁ hw
  have hs := (Span.step c hlt ha.left).trans hs
  token_munch hs (Token.foldlM_cons e₁ e) (hq r hr) (fun _ _ _ => ha.not_header) $
    hd.imp_right fun ⟨hd, hb⟩ => ⟨hd, (h' _ hb (skip_stop f hf _ hd)).imp_right (· r hr)⟩

/-- **A literal of plain bytes is the longest token**, given that the automaton reads it to `done`. -/
theorem quoted_munch (f : UInt8 → Bool) (hf) (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isPlain (byte c hlt)) (hd : (skip f hf (past c hlt ha)).pos.toNat < s.bytes.size)
    (he : Plain.isPlain (byte _ hd)) (h : ∀ w, (∀ y ∈ w, ∃ b, f b ∧ y = Char.ofUInt8 b) →
      (skip f hf (past c hlt ha)).pos.toNat = (past c hlt ha).pos.toNat + w.length →
      let l := Char.ofUInt8 (byte c hlt) :: (w ++ [Char.ofUInt8 (byte _ hd)])
      l.foldlM Token.step .start = some .done ∧ ∀ c x, ¬HeaderName (l ++ c :: x)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (past (skip f hf (past c hlt ha)) hd he)))) :=
  let ⟨w, hs, hw⟩ := skip_spec f hf (past c hlt ha)
  have h := h w hw hs.pos_eq
  done_munch (((Span.step c hlt ha).trans hs).trans (Span.step _ hd he)) h.left fun _ => h.right

theorem string_read : ∀ {a e : UInt8}, a = 0x22 → e = 0x22 →
    (∀ y ∈ w, ∃ b, Plain.isSChar b ∧ y = Char.ofUInt8 b) →
    let l := Char.ofUInt8 a :: (w ++ [Char.ofUInt8 e])
    l.foldlM Token.step .start = some .done ∧ ∀ c x, ¬HeaderName (l ++ c :: x)
  | _, _, rfl, rfl, hw =>
    let ⟨_, .head _, h⟩ := read_run Plain.str (.head _) hw
    ⟨Token.foldlM_cons (r := .str) rfl $ Token.foldlM_trans h rfl, fun _ _ => HeaderName.quote_stop⟩

theorem char_read : ∀ {a e : UInt8}, a = 0x27 → e = 0x27 →
    (∀ y ∈ w, ∃ b, Plain.isCChar b ∧ y = Char.ofUInt8 b) → w ≠ [] →
    let l := Char.ofUInt8 a :: (w ++ [Char.ofUInt8 e])
    l.foldlM Token.step .start = some .done ∧ ∀ c x, ¬HeaderName (l ++ c :: x)
  | _, _, rfl, rfl, hw, hn => match w, hw, hn with
    | _ :: _, hw, _ =>
      let ⟨⟨b, hb, e⟩, hw⟩ := List.forall_mem_cons.mp hw
      let ⟨_, .head _, h⟩ := read_run Plain.ch (.head _) hw
      ⟨Token.foldlM_cons (r := .ch0) rfl $ Token.foldlM_cons (e ▸ Plain.ch0 b hb) $ Token.foldlM_trans h rfl,
        fun _ _ => HeaderName.not_start (by decide) (by decide)⟩

end

/-- A punctuator's first byte is the longest token, if no punctuator goes on with the byte after it. -/
theorem punct1_munch {header} {c d : Utf8.Cursor s} {a : UInt8}
    (hs : Span c d [Char.ofUInt8 a]) (ha : Plain.Starts a)
    (hq : ∃ q ∈ Plain.puncts, Token.step .start (Char.ofUInt8 a) = some q)
    (h : Stop d (fun b => Plain.isPlain b && !Plain.isPunctCont b)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  let ⟨q, hm, hq⟩ := hq
  token_munch hs (Token.foldlM_cons hq rfl) ((by decide : ∀ q ∈ Plain.puncts, Token.accept q) q hm)
    (fun _ _ _ => ha.not_header) $ h.imp_right fun ⟨hd, hb⟩ => ⟨hd, (Plain.punct_stop _ hb).imp_right (· q hm)⟩

/-! ### Line comments -/

/-- **A line comment of plain bytes** is the longest line comment, if a new-line or the end comes
after it. -/
theorem lineComment_munch {c c₂ : Utf8.Cursor s} (hs : Span c c₂ ['/', '/'])
    (h : Stop (skip Plain.isLineChar (Plain.lineChar · · |>.left) c₂) (· == 0x0A)) :
    MaxMunch LineComment (toList (ofCursor c))
      (some (toList (ofCursor (skip Plain.isLineChar (Plain.lineChar · · |>.left) c₂)))) :=
  let ⟨w, hs', hw⟩ := skip_spec Plain.isLineChar (Plain.lineChar · · |>.left) c₂
  have hw y (hy : y ∈ w) : y ≠ '\n' := let ⟨b, hb, e⟩ := hw y hy; e ▸ (Plain.lineChar b hb).right
  munch_of_stop (hs.trans hs') ⟨w, rfl, hw⟩ $
    h.imp_right fun ⟨hd, hb⟩ => ⟨hd, eq_of_beq hb ▸ rfl, fun x ⟨v, e, h⟩ =>
      have e : w ++ _ :: x = v := (List.cons.inj (List.cons.inj e).right).right
      h '\n' (e ▸ List.mem_append_right w (eq_of_beq hb ▸ .head x)) rfl⟩

/-! ### Block comments -/

/-- A block comment of plain bytes, from after its `/*` to after the first `*/`; `star` says
whether the byte before `c` was `*`. None at a byte that is not plain, or at the end. -/
def skipBlock (star : Bool) (c : Utf8.Cursor s) : Option (Utf8.Cursor s) :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    let b := s.bytes.uget c.pos hlt
    if hp : Plain.isPlain b then
      let c' := past c hlt hp
      if star && b == 0x2F then some c'
      else skipBlock (b == 0x2A) c'
    else none
  else none
termination_by s.bytes.size - c.pos.toNat
decreasing_by exact Nat.sub_lt_of_eq_add hlt Nat.one_pos (pos_ascii c hlt _)

/-- What `skipBlock` read is a span, and it stops where `BlockComment.afterClose` does. -/
theorem skipBlock_spec (star : Bool) (c : Utf8.Cursor s) : ∀ {d}, skipBlock star c = some d →
    (∃ w : List Char, Span c d w) ∧
    BlockComment.afterClose ((if star then ['*'] else []) ++ toList (ofCursor c)) = some (toList (ofCursor d)) :=
  skipBlock.induct_unfolding (motive := fun star c r => ∀ {d}, r = some d → (∃ w : List Char, Span c d w) ∧
      BlockComment.afterClose ((if star then ['*'] else []) ++ toList (ofCursor c)) = some (toList (ofCursor d)))
    (fun star c _ hlt hp h {_} hd =>
      match star, Bool.and_eq_true_iff.mp h with
      | _, ⟨rfl, hb⟩ => Option.some.inj hd ▸ ⟨⟨_, Span.step c hlt hp⟩,
        toList_plain c hlt hp ▸ Plain.char_of_eq (x := '/') (eq_of_beq hb) ▸ rfl⟩)
    (fun star c _ hlt hp h ih {_} hd =>
      let ⟨⟨_, hs⟩, ha⟩ := ih hd
      let ⟨h₁, h₂⟩ := Plain.beq_star_slash (s.bytes.uget c.pos hlt)
      ⟨⟨_, (Span.step c hlt hp).trans hs⟩,
        toList_plain c hlt hp ▸ (BlockComment.afterClose_step (h₂ ▸ h)).trans (h₁ ▸ ha)⟩)
    (fun _ _ _ _ _ {_} => nofun)
    (fun _ _ _ {_} => nofun)
    star c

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
      have ⟨ha, hq⟩ := Plain.nondigit _ ha
      let d := skip Plain.isIdent Plain.plain_of_ident (past c hlt ha.left)
      withStop d Plain.identStop
        (fun hs => k .ident $ mkPP p hlt ha.left ha.right.left $ lexemeSpan p d (d.pos - c.pos).toNat
          (span_step_skip _ _ c hlt ha.left)
          (run_munch Plain.ids c hlt ha hq Plain.ident Plain.ident_stop (by decide) hs))
        (fun _ => k .identModel ⟨element? header p, rfl⟩)
    -- A preprocessing number: a digit, then letters, digits, `_` and `.`, up to `numberStop`.
    else if ha : Plain.isDigit a then
      have ⟨ha, hq⟩ := Plain.digit _ ha
      let d := skip Plain.isNumber Plain.plain_of_number (past c hlt ha.left)
      withStop d Plain.numberStop
        (fun hs => k .number $ mkPP p hlt ha.left ha.right.left $ lexemeSpan p d (d.pos - c.pos).toNat
          (span_step_skip _ _ c hlt ha.left)
          (run_munch Plain.nums c hlt ha hq Plain.number Plain.number_stop (by decide) hs))
        (fun _ => k .numberModel ⟨element? header p, rfl⟩)
    -- A string literal, to the next `"`.
    else if ha : a = 0x22 then
      have hp : Plain.isPlain a := Plain.plain_of_eq ha
      let d := skip Plain.isSChar Plain.plain_of_schar (past c hlt hp)
      if hd : d.pos < s.usize then
        have hd := d.lt_of_lt_usize hd
        if he : s.bytes.uget d.pos hd = 0x22 then
          have hp' : Plain.isPlain (s.bytes.uget d.pos hd) := Plain.plain_of_eq he
          have hs := span_quoted Plain.isSChar Plain.plain_of_schar c hlt hp hd hp'
          let d := past d hd hp'
          let t := lexemeSpan p d (d.pos - c.pos).toNat hs.left $
            quoted_munch _ _ c hlt hp hd hp' fun _ hw _ => string_read ha he hw
          k .string ⟨some (.ppToken t),
            element?_of_ppToken_long t (toList_plain c hlt hp) (Plain.not_slash ha) hs.right⟩
        else k .stringModel ⟨element? header p, rfl⟩
      else k .stringModel ⟨element? header p, rfl⟩
    -- A character constant, to the next `'`, not right after the first.
    else if ha : a = 0x27 then
      have hp : Plain.isPlain a := Plain.plain_of_eq ha
      let c₁ := past c hlt hp
      let d := skip Plain.isCChar Plain.plain_of_cchar c₁
      if hd : d.pos < s.usize then
        have hd := d.lt_of_lt_usize hd
        if he : s.bytes.uget d.pos hd = 0x27 ∧ d.pos ≠ c₁.pos then
          have hp' : Plain.isPlain (s.bytes.uget d.pos hd) := Plain.plain_of_eq he.left
          have hs := span_quoted Plain.isCChar Plain.plain_of_cchar c hlt hp hd hp'
          let d := past d hd hp'
          let t := lexemeSpan p d (d.pos - c.pos).toNat hs.left $
            quoted_munch _ _ c hlt hp hd hp' fun _ hw hpos => char_read ha he.left hw
              fun hn => he.right $ USize.toNat_inj.mp $ hpos.trans $ hn ▸ rfl
          k .char ⟨some (.ppToken t),
            element?_of_ppToken_long t (toList_plain c hlt hp) (Plain.not_slash ha) hs.right⟩
        else k .charModel ⟨element? header p, rfl⟩
      else k .charModel ⟨element? header p, rfl⟩
    -- A punctuator that no punctuator continues.
    else if ha : Plain.isSolo a then
      have ⟨ha, hq⟩ := Plain.solo _ ha
      have hs := Span.step c hlt ha.left
      k .solo $ mkPP p hlt ha.left ha.right.left $ lexemeSpan p (past c hlt ha.left) 1 ⟨_, hs, rfl⟩ $
        done_munch hs (Token.foldlM_cons hq rfl) fun _ _ _ => ha.not_header
    -- Another punctuator: one byte, two, or else the verified lexers.
    else if hpu : Plain.isPunct a then
      have ⟨ha, hq⟩ := Plain.punct _ hpu
      have hs := Span.step c hlt ha.left
      let c₁ := past c hlt ha.left
      if h₁ : c₁.pos < s.usize then
        have h₁ := c₁.lt_of_lt_usize h₁
        let b := s.bytes.uget c₁.pos h₁
        if hb : Plain.isPlain b && !Plain.isPunctCont b then
          k .punct1 $ mkPP p hlt ha.left ha.right.left $ lexemeSpan p c₁ 1 ⟨_, hs, rfl⟩ $
            punct1_munch hs ha hq $ .inr ⟨h₁, hb⟩
        else if hb : Plain.isPunct2Max a b then
          have ⟨hb, hq⟩ := Plain.punct2 hb
          have hs := Span.step₂ c hlt ha.left h₁ hb
          k .punct2 $ mkPP p hlt ha.left ha.right.left $ lexemeSpan p (past c₁ h₁ hb) 2 ⟨_, hs, rfl⟩ $
            done_munch hs (Token.foldlM_pair hq) fun _ _ _ => ha.not_header
        else k .punctModel ⟨element? header p, rfl⟩
      else k .punct1 $ mkPP p hlt ha.left ha.right.left $ lexemeSpan p c₁ 1 ⟨_, hs, rfl⟩ $
        punct1_munch hs ha hq $ .inl h₁
    -- `/`: a line comment, a block comment, or else the verified lexers.
    else if ha : a = 0x2F then
      have hp : Plain.isPlain a := Plain.plain_of_eq ha
      let c₁ := past c hlt hp
      if h₁ : c₁.pos < s.usize then
        have h₁ := c₁.lt_of_lt_usize h₁
        if hb : s.bytes.uget c₁.pos h₁ = 0x2F then
          have hp₁ : Plain.isPlain (s.bytes.uget c₁.pos h₁) := Plain.plain_of_eq hb
          let c₂ := past c₁ h₁ hp₁
          let d := skip Plain.isLineChar (Plain.lineChar · · |>.left) c₂
          have hs : Span c c₂ ['/', '/'] := Span.ofEq₂ c hlt hp h₁ hp₁ ha hb
          withStop d (· == 0x0A)
            (fun hd =>
              let t := lexemeSpan p d (d.pos - c.pos).toNat
                (let ⟨_, hs', _⟩ := skip_spec Plain.isLineChar (Plain.lineChar · · |>.left) c₂
                 ⟨_, hs.trans hs', (hs.trans hs').toOffset⟩)
                (lineComment_munch hs hd)
              k .lineComment ⟨some (.lineComment t), element?_of_lineComment t hs.toList_eq⟩)
            (fun _ => k .lineCommentModel ⟨element? header p, rfl⟩)
        else if hb : s.bytes.uget c₁.pos h₁ = 0x2A then
          have hp₁ : Plain.isPlain (s.bytes.uget c₁.pos h₁) := Plain.plain_of_eq hb
          let c₂ := past c₁ h₁ hp₁
          have hs : Span c c₂ ['/', '*'] := Span.ofEq₂ c hlt hp h₁ hp₁ ha hb
          match hd : skipBlock false c₂ with
          | some d =>
            have ⟨hs', ha⟩ := skipBlock_spec false c₂ hd
            let t := lexemeSpan p d (d.pos - c.pos).toNat
              (let ⟨_, hs'⟩ := hs'; ⟨_, hs.trans hs', (hs.trans hs').toOffset⟩)
              (hs.toList_eq ▸ ha ▸ BlockComment.munch_afterClose (toList (ofCursor c₂)))
            k .blockComment ⟨some (.blockComment t), element?_of_blockComment t hs.toList_eq⟩
          | none => k .blockCommentModel ⟨element? header p, rfl⟩
        else k .slashModel ⟨element? header p, rfl⟩
      else k .slashModel ⟨element? header p, rfl⟩
    -- `.` alone; `.` before a digit or `.` goes to the verified lexers.
    else if ha : a = 0x2E then
      have ⟨ha, hq⟩ := Plain.dot _ ha
      have hs := Span.step c hlt ha.left
      let c₁ := past c hlt ha.left
      withStop c₁ (fun b => Plain.isPlain b && !Plain.isDigit b && b != 0x2E)
        (fun h => k .dot $ mkPP p hlt ha.left ha.right.left $ lexemeSpan p c₁ 1 ⟨_, hs, rfl⟩ $
          token_munch hs (Token.foldlM_cons hq rfl) rfl (fun _ _ _ => ha.not_header) $
            h.imp_right fun ⟨h, hb⟩ => ⟨h, Plain.dot_stop _ hb⟩)
        (fun _ => k .dotModel ⟨element? header p, rfl⟩)
    -- `<`, `<=`, `<<`, where no header name can start.
    else if ha : !header && a == 0x3C then
      match header, ha with
      | false, ha =>
      have ⟨hp, hne, hq⟩ := Plain.lt _ (eq_of_beq ha)
      have hs := Span.step c hlt hp
      let c₁ := past c hlt hp
      if h₁ : c₁.pos < s.usize then
        have h₁ := c₁.lt_of_lt_usize h₁
        let b := s.bytes.uget c₁.pos h₁
        if hb : b = 0x3D then
          have ⟨hb, hq'⟩ := Plain.ltEq _ hb
          have hs := Span.step₂ c hlt hp h₁ hb
          k .lt $ mkPP p hlt hp hne $ lexemeSpan p (past c₁ h₁ hb) 2 ⟨_, hs, rfl⟩ $
            done_munch hs (Token.foldlM_cons hq $ Token.foldlM_cons hq' rfl) nofun
        else if hb : b = 0x3C then
          have ⟨hb, hq'⟩ := Plain.ltLt _ hb
          have hs := Span.step₂ c hlt hp h₁ hb
          let c₂ := past c₁ h₁ hb
          withStop c₂ (fun b => Plain.isPlain b && b != 0x3D)
            (fun h => k .lt $ mkPP p hlt hp hne $ lexemeSpan p c₂ 2 ⟨_, hs, rfl⟩ $
              token_munch hs (Token.foldlM_cons hq $ Token.foldlM_cons hq' rfl) rfl nofun $
                h.imp_right fun ⟨h, hb⟩ => ⟨h, Plain.ltLt_stop _ hb⟩)
            (fun _ => k .ltModel ⟨element? false p, rfl⟩)
        else if hb : Plain.isPlain b && b != 0x3D && b != 0x3C && b != 0x3A && b != 0x25 then
          k .lt $ mkPP p hlt hp hne $ lexemeSpan p c₁ 1 ⟨_, hs, rfl⟩ $
            token_munch hs (Token.foldlM_cons hq rfl) rfl nofun $ .inr ⟨h₁, Plain.lt_stop _ hb⟩
        else k .ltModel ⟨element? false p, rfl⟩
      else k .lt $ mkPP p hlt hp hne $ lexemeSpan p c₁ 1 ⟨_, hs, rfl⟩ $
        token_munch hs (Token.foldlM_cons hq rfl) rfl nofun $ .inl h₁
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
