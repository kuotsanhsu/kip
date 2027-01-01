module

public import C17.Impl.FastPath.Span
public import C17.Impl.Plain.Token
public import C17.Theory.Comment
import C17.Impl.TokenAutomaton.Lang
import C17.Theory.MaxMunch
import C17.Data.Nat

/-! # Spans that are the longest lexeme

For each reader of `C17.Impl.FastPath`: what it reads, and where it stops, make its lexeme the
longest. -/

namespace FiniteStream.Phase2

variable {s : Utf8.Source}

public section

/-! ### White space -/

/-- White space of plain bytes is the longest, if the byte after it is plain or the end. -/
theorem space_munch (c : Utf8.Cursor s) :
    let d := skip Plain.isSpace Plain.plain_of_space c
    Stop d (Plain.isPlain ·) → MaxMunch WhiteSpaces (toList (ofCursor c)) (some (toList (ofCursor d))) := fun h =>
  let ⟨w, hs, hw⟩ := skip_spec Plain.isSpace Plain.plain_of_space c
  have hw x (hx : x ∈ w) : WhiteSpace x :=
    let ⟨b, hb, e⟩ := hw x hx
    e ▸ (Plain.space_iff b).mp hb
  munch_of_stop hs hw $
    h.imp_right fun ⟨hlt, hb⟩ => ⟨hlt, hb, fun _ hx => Bool.false_ne_true $
      (skip_stop Plain.isSpace Plain.plain_of_space c hlt).symm.trans $
      (Plain.space_iff _).mpr $ hx _ $ List.mem_append_right w $ .head _⟩

/-! ### Preprocessing tokens

Each reader follows the automaton (`Token.step`) through the characters of its bytes, to a state
that accepts and does not take what comes next: so what it read is the longest token
(`PreprocessingToken.stop`), but for header names, which start with `<` or `"`. -/

section
variable {header : Bool} {c d : Utf8.Cursor s} {w : List Char} {q : Token.State}

/-- **What the automaton read from `c` to `d` is the longest token**, if its state does not take the
byte at `d`. -/
theorem token_munch (hs : Span c d w) (hw : Token.read .start w = .to q) (hq : Token.accept q)
    (hh : header → ∀ c x, ¬HeaderName (w ++ c :: x))
    (h : Stop d fun b => Plain.isPlain b ∧ Token.step q (Char.ofUInt8 b) = .stop) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  munch_of_stop hs (.of_read hw hq) $
    h.imp_right fun ⟨hd, hb, hn⟩ => ⟨hd, hb, fun x => PreprocessingToken.stop hw hq hn (hh · _ x)⟩

/-- What the automaton read to `done` is the longest token, whatever comes next. -/
theorem done_munch (hs : Span c d w) (hw : Token.read .start w = .to .done)
    (hh : header → ∀ c x, ¬HeaderName (w ++ c :: x)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  hs.toList_eq ▸ .of_longest (.of_read hw rfl) fun c x => PreprocessingToken.stop hw rfl rfl (hh · c x)

/-- States `P` read what `skip` skips, if each takes each of its bytes to one of them. -/
theorem read_run {P : Token.State → Bool} {f : UInt8 → Bool}
    (h : ∀ b, f b → ∀ q, P q → Token.Leads P q [Char.ofUInt8 b]) : ∀ {w : List Char} {q},
    P q → (∀ y ∈ w, ∃ b, f b ∧ y = Char.ofUInt8 b) → Token.Leads P q w
  | [], q, hq, _ => ⟨q, rfl, hq⟩
  | y :: _, q, hq, hw =>
    let ⟨⟨b, hb, e⟩, hw⟩ := List.forall_mem_cons.mp hw
    have : Token.Leads P q [y] := e ▸ h b hb q hq
    this.append fun _ hr => read_run h hr hw

/-- One state reads what `skip` skips, if each of its bytes keeps to it. -/
theorem read_same {f : UInt8 → Bool} (h : ∀ b, f b → Token.step q (Char.ofUInt8 b) = .to q) : ∀ {w : List Char},
    (∀ y ∈ w, ∃ b, f b ∧ y = Char.ofUInt8 b) → Token.read q w = .to q
  | [], _ => rfl
  | _ :: _, hw =>
    let ⟨⟨b, hb, e⟩, hw⟩ := List.forall_mem_cons.mp hw
    Token.read_cons (e ▸ h b hb) $ read_same h hw

/-- **A run of plain bytes is the longest token**: its first byte leads to one of the states `P`,
`skip f` keeps to them, and none takes a byte of `S` that `f` leaves. -/
theorem run_munch (P : Token.State → Bool) {f S : UInt8 → Bool} {hf} (c : Utf8.Cursor s)
    (hlt : c.pos.toNat < s.bytes.size) (ha : Plain.Starts (byte c hlt))
    (h₀ : Token.Leads P .start [Char.ofUInt8 (byte c hlt)])
    (h : ∀ b, f b → ∀ q, P q → Token.Leads P q [Char.ofUInt8 b])
    (h' : ∀ b, S b → f b = false → Plain.isPlain b ∧ ∀ q, P q → Token.step q (Char.ofUInt8 b) = .stop)
    (hq : ∀ q, P q → Token.accept q) :
    let d := skip f hf (past c hlt ha.left)
    Stop d (S ·) → MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) := fun hd =>
  let ⟨_, hs, hw⟩ := skip_spec f hf (past c hlt ha.left)
  let ⟨r, e, hr⟩ := h₀.append fun _ hq => read_run h hq hw
  token_munch ((Span.step c hlt ha.left).trans hs) e (hq r hr) (fun _ _ _ => ha.not_header) $
    hd.imp_right fun ⟨hd, hb⟩ => ⟨hd, (h' _ hb (skip_stop f hf _ hd)).imp_right (· r hr)⟩

/-- **A literal of plain bytes is the longest token**, if the automaton reads it to `done`. -/
theorem quoted_munch (f : UInt8 → Bool) (hf) (c : Utf8.Cursor s) (hlt : c.pos.toNat < s.bytes.size)
    (ha : Plain.isPlain (byte c hlt)) (hd : (skip f hf (past c hlt ha)).pos.toNat < s.bytes.size)
    (he : Plain.isPlain (byte _ hd)) (h : ∀ w, (∀ y ∈ w, ∃ b, f b ∧ y = Char.ofUInt8 b) →
      (skip f hf (past c hlt ha)).pos.toNat = (past c hlt ha).pos.toNat + w.length →
      let l := Char.ofUInt8 (byte c hlt) :: (w ++ [Char.ofUInt8 (byte _ hd)])
      Token.read .start l = .to .done ∧ ∀ c x, ¬HeaderName (l ++ c :: x)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c))
      (some (toList (ofCursor (past (skip f hf (past c hlt ha)) hd he)))) :=
  let ⟨w, hs, hw⟩ := skip_spec f hf (past c hlt ha)
  have h := h w hw hs.pos_eq
  done_munch (((Span.step c hlt ha).trans hs).trans (Span.step _ hd he)) h.left fun _ => h.right

theorem string_read : ∀ {a e : UInt8}, a = 0x22 → e = 0x22 →
    (∀ y ∈ w, ∃ b, Plain.isSChar b ∧ y = Char.ofUInt8 b) →
    let l := Char.ofUInt8 a :: (w ++ [Char.ofUInt8 e])
    Token.read .start l = .to .done ∧ ∀ c x, ¬HeaderName (l ++ c :: x)
  | _, _, rfl, rfl, hw =>
    ⟨Token.read_cons (r := .str) rfl $ Token.read_trans (read_same Plain.str hw) rfl, fun _ _ => HeaderName.quote_stop⟩

theorem char_read : ∀ {a e : UInt8}, a = 0x27 → e = 0x27 →
    (∀ y ∈ w, ∃ b, Plain.isCChar b ∧ y = Char.ofUInt8 b) → w ≠ [] →
    let l := Char.ofUInt8 a :: (w ++ [Char.ofUInt8 e])
    Token.read .start l = .to .done ∧ ∀ c x, ¬HeaderName (l ++ c :: x)
  | _, _, rfl, rfl, hw, hn => match w, hw, hn with
    | _ :: _, hw, _ =>
      let ⟨⟨b, hb, e⟩, hw⟩ := List.forall_mem_cons.mp hw
      have h := read_same Plain.ch hw
      ⟨Token.read_cons (r := .ch0) rfl $ Token.read_cons (e ▸ Plain.ch0 b hb) $ Token.read_trans h rfl,
        fun _ _ => HeaderName.not_start (by decide) (by decide)⟩

end

/-- A punctuator's first byte is the longest token, if none goes on with the byte after it. -/
theorem punct1_munch {header} {c d : Utf8.Cursor s} {a : UInt8}
    (hs : Span c d [Char.ofUInt8 a]) (ha : Plain.Starts a)
    (hq : Token.Leads Plain.isPunct1 .start [Char.ofUInt8 a]) (h : Stop d (Plain.punctStop ·)) :
    MaxMunch (PreprocessingToken header) (toList (ofCursor c)) (some (toList (ofCursor d))) :=
  let ⟨q, hq, hm⟩ := hq
  token_munch hs hq (Plain.isPunct1_accept q hm)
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
whether the byte before `c` was `*`. At a byte that is not plain, or at the end, it gives up and
returns the start of the file, where no comment ends: an `Option` would be allocated. -/
def skipBlock (star : Bool) (c : Utf8.Cursor s) : Utf8.Cursor s :=
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    let b := s.bytes.uget c.pos hlt
    if hp : Plain.isPlain b then
      let c' := past c hlt hp
      if star && b == 0x2F then c'
      else skipBlock (b == 0x2A) c'
    else .start s
  else .start s
termination_by s.bytes.size - c.pos.toNat
decreasing_by exact Nat.sub_lt_of_eq_add hlt Nat.one_pos (c.pos_ascii hlt _)

/-- What `skipBlock` read is a span, and it stops where `BlockComment.afterClose` does. -/
theorem skipBlock_spec (star : Bool) (c : Utf8.Cursor s) : (skipBlock star c).pos ≠ 0 →
    (∃ w : List Char, Span c (skipBlock star c) w) ∧ BlockComment.afterClose
      ((if star then ['*'] else []) ++ toList (ofCursor c)) = some (toList (ofCursor (skipBlock star c))) :=
  skipBlock.induct_unfolding (motive := fun star c d => d.pos ≠ 0 → (∃ w : List Char, Span c d w) ∧
      BlockComment.afterClose ((if star then ['*'] else []) ++ toList (ofCursor c)) = some (toList (ofCursor d)))
    (fun star c _ hlt hp h _ =>
      match star, Bool.and_eq_true_iff.mp h with
      | _, ⟨rfl, hb⟩ => ⟨⟨_, Span.step c hlt hp⟩,
        toList_plain c hlt hp ▸ Plain.char_of_eq (x := '/') (eq_of_beq hb) ▸ rfl⟩)
    (fun star c _ hlt hp h ih hd =>
      let ⟨⟨_, hs⟩, ha⟩ := ih hd
      let ⟨h₁, h₂⟩ := Plain.beq_star_slash (s.bytes.uget c.pos hlt)
      ⟨⟨_, (Span.step c hlt hp).trans hs⟩,
        toList_plain c hlt hp ▸ (BlockComment.afterClose_step (h₂ ▸ h)).trans (h₁ ▸ ha)⟩)
    (fun _ _ _ _ _ h => nomatch h rfl)
    (fun _ _ _ h => nomatch h rfl)
    star c

end

end FiniteStream.Phase2
