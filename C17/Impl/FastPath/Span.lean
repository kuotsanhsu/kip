module

public import C17.Impl.Lexeme
public import C17.Impl.Phase2
public import C17.Impl.Plain.Classes -- shake: keep
import C17.Theory.MaxMunch
import C17.Data.Nat

/-! # Spans of plain bytes

Over a plain byte (`Plain.isPlain`) the stream of phases 1 and 2 (`Phase2`) yields the byte as a
character and moves one byte on (`Phase2.next?_plain`): no decoding, no lookahead. So bytes can be
read in a loop (`skip`), and what it reads is a `Span`; spans compose. -/

namespace FiniteStream.Phase2

variable {s : Utf8.Source}

public section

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
  next?_eq_none.mp $ Splices.next?_of_none $ Trigraphs.next?_of_none $ c.next?_end h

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
  pos_eq := c.pos_ascii h _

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
@[expose, inline]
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
decreasing_by exact Nat.sub_lt_of_eq_add hlt Nat.one_pos (c.pos_ascii hlt _)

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

end

end FiniteStream.Phase2
