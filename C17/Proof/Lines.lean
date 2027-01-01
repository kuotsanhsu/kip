module

public import C17.Impl.Scan.Phase2
import all C17.Impl.FiniteStream
import all C17.Impl.NewLines
import all C17.Impl.Scan
import all C17.Impl.Scan.Phase2
import all C17.Impl.Splice
import all C17.Impl.Trigraph
import C17.Proof.Utf8
import C17.Theory.Phases

/-! # Physical lines

**6.10.4p2**: the line number of a token is one more than the number of new-line characters read
or introduced in translation phase 1 before it. `LineCounter` counts new-line bytes instead, from
byte offsets, once per lexeme. This module shows the two agree:

* `countNewLines_eq`: `countNewLines` counts the bytes 10 between two offsets;
* `LineCounter.advance_line`: a counter that holds the new-line bytes before its offset still does
  after `advance`;
* `count_utf8Encode`: in UTF-8 the byte 10 encodes `'\n'` and is in no other character, so a
  valid prefix of the file has as many new-line bytes as new-line characters;
* `Utf8.Cursor.newLines`: before any cursor, the characters read have as many new-lines as the
  bytes before its offset;
* `count_trigraphs`: replacing trigraph sequences neither adds nor removes new-lines.

So the counter's line at a lexeme is the number of new-lines phase 1 read before it, counted from 0;
spliced new-lines count, as 6.10.4p2 requires.

Reading moves forward in the file (`Phase2.byteOffset_lt`), so the counter that phase 3 moves along
is right wherever a line is given: to `emit` (`Utf8.Source.phase3_withLine`), for undefined
behavior, and for the whole file (`Utf8.Source.lines_count`). -/

open FiniteStream

/-! ## Counting bytes -/

namespace countNewLines

/-- A byte counts one more, while the count fits. -/
theorem toNat_add_toUInt8 {n : UInt8} (h : n.toNat < 255) (b : Bool) : (n + b.toUInt8).toNat = n.toNat + b.toNat := by
  cases b <;> simp [UInt8.toNat_add, Bool.toUInt8] <;> omega

theorem foldl_eq : ∀ {l : List UInt8} {n : UInt8}, n.toNat + l.length < 256 →
    (l.foldl (fun n b => n + (b == 10).toUInt8) n).toNat = n.toNat + l.count 10
  | [], _, _ => rfl
  | b :: l, n, h =>
    have h : n.toNat + (l.length + 1) < 256 := h
    have e := toNat_add_toUInt8 (n := n) (by omega) (b == 10)
    have := (b == 10).toNat_le
    calc (l.foldl _ (n + (b == 10).toUInt8)).toNat
     _ = (n + (b == 10).toUInt8).toNat + l.count 10 := foldl_eq (by omega)
     _ = n.toNat + (b :: l).count 10 := by
      rw [e, List.count_cons, Nat.add_assoc, Nat.add_comm _ (l.count 10)]
      cases b == 10 <;> rfl

open ByteArray (block)

theorem go_eq {a : ByteArray} {j : USize} (hj : j ≤ a.usize) (i : USize) (n : Nat) :
    go a hj i n = n + (a.block i.toNat j.toNat).count 10 := by
  rw [go]
  split
  next hi =>
    match ByteArray.blockEnd i j hi with
    | ⟨k, hk⟩ =>
    have h₁ := USize.lt_iff_toNat_lt.mp hk.left
    have h₂ := USize.le_iff_toNat_le.mp hk.right.left
    have hl : (a.block i.toNat k.toNat).length ≤ k.toNat - i.toNat := List.length_take_le ..
    have e : a.block i.toNat j.toNat = a.block i.toNat k.toNat ++ a.block k.toNat j.toNat := by
      rw [block, show j.toNat - i.toNat = (k.toNat - i.toNat) + (j.toNat - k.toNat) by omega,
        List.take_add, List.drop_drop, show i.toNat + (k.toNat - i.toNat) = k.toNat by omega]
      rfl
    show go a hj k _ = _
    rw [go_eq hj, ByteArray.foldBlock_eq, foldl_eq (by simpa using by omega), e, List.count_append, Nat.add_assoc]
    simp
  next hi => simp [ByteArray.block_of_le (Nat.le_of_not_lt $ hi ∘ USize.lt_iff_toNat_lt.mpr)]
termination_by j.toNat - i.toNat
decreasing_by omega

end countNewLines

/-- **`countNewLines` counts the bytes 10** from offset `i` up to `j`, onto `n`. -/
public
theorem countNewLines_eq {a : ByteArray} (hs : a.size < USize.size) (i j : USize) (n : Nat) :
    countNewLines a i j n = n + ((a.data.toList.drop i.toNat).take (j.toNat - i.toNat)).count 10 := by
  rw [countNewLines]
  split
  next h => exact countNewLines.go_eq h i n
  next h =>
    have h := USize.lt_iff_toNat_lt.mp (USize.not_le.mp h)
    rw [ByteArray.toNat_usize_of_lt hs] at h
    rw [countNewLines.go_eq, ByteArray.toNat_usize_of_lt hs, ByteArray.block, List.take_of_length_le (by simp),
      List.take_of_length_le (by simp; omega)]

/-- What a counter holds: the new-line bytes before its offset. -/
public
def LineCounter.Holds (a : ByteArray) (c : LineCounter) : Prop :=
  c.line = (a.data.toList.take c.offset.toNat).count 10

/-- A counter at the start holds. -/
public
theorem LineCounter.holds_start (a : ByteArray) : LineCounter.Holds a {} := by simp [Holds]

/-- **Advancing keeps the count**: moved forward to `offset`, a counter holds the new-line bytes
before `offset`. -/
public
theorem LineCounter.advance_line {a : ByteArray} (hs : a.size < USize.size) {c : LineCounter} (h : c.Holds a) {offset : USize}
    (hle : c.offset ≤ offset) : (c.advance a offset).Holds a :=
  let l := a.data.toList
  calc countNewLines a c.offset offset c.line
   _ = c.line + ((l.drop c.offset.toNat).take (offset.toNat - c.offset.toNat)).count 10 :=
    countNewLines_eq hs c.offset offset c.line
   _ = (l.take c.offset.toNat).count 10 + ((l.drop c.offset.toNat).take (offset.toNat - c.offset.toNat)).count 10 :=
    congrArg (· + _) h
   _ = (l.take c.offset.toNat ++ (l.drop c.offset.toNat).take (offset.toNat - c.offset.toNat)).count 10 :=
    (List.count_append ..).symm
   _ = (l.take (c.offset.toNat + (offset.toNat - c.offset.toNat))).count 10 :=
    congrArg (List.count 10) (List.take_add ..).symm
   _ = (l.take offset.toNat).count 10 :=
    congrArg (fun k => (l.take k).count 10) (Nat.add_sub_cancel' (USize.le_iff_toNat_le.mp hle))

/-! ## New-line bytes are new-line characters -/

/-- A byte `UInt8.ofNat n` is 10 only if `n` is, modulo 256. -/
theorem mod_of_ofNat_eq_ten {n : Nat} (e : UInt8.ofNat n = 10) : n % 256 = 10 :=
  (UInt8.toNat_ofNat ..).symm.trans (congrArg UInt8.toNat e)

theorem eq_nl_of_toNat {c : Char} (h : c.val.toNat = 10) : c = '\n' :=
  Char.ext (UInt32.toNat_inj.mp h)

/-- In UTF-8 the byte 10 is `'\n'`, and part of no other character. -/
public
theorem count_utf8EncodeChar (c : Char) :
    (String.utf8EncodeChar c).count 10 = if c = '\n' then 1 else 0 := by
  grind [String.utf8EncodeChar, mod_of_ofNat_eq_ten, eq_nl_of_toNat]

/-- **A string's UTF-8 encoding has as many bytes 10 as the string has new-lines.** -/
public
theorem count_utf8Encode : ∀ l : List Char, l.utf8Encode.data.toList.count 10 = l.count '\n'
  | [] => by simp
  | c :: l =>
    have ih := count_utf8Encode l
    calc (c :: l).utf8Encode.data.toList.count 10
     _ = ([c].utf8Encode ++ l.utf8Encode).data.toList.count 10 :=
      congrArg (fun b : ByteArray => b.data.toList.count 10) List.utf8Encode_cons
     _ = ((String.utf8EncodeChar c).toByteArray ++ l.utf8Encode).data.toList.count 10 :=
      congrArg (fun b : ByteArray => (b ++ l.utf8Encode).data.toList.count 10) List.utf8Encode_singleton
     _ = (c :: l).count '\n' := by simp [ih, count_utf8EncodeChar, List.count_cons, Nat.add_comm]

/-- A trigraph sequence neither ends in nor stands for a new-line. -/
theorem trigraph?_ne_nl {c d : Char} (h : trigraph? c = some d) : c ≠ '\n' ∧ d ≠ '\n' := by
  unfold trigraph? at h; split at h <;> cases h <;> decide

/-- Trigraph sequences neither contain nor stand for a new-line. -/
public
theorem count_trigraphs (l : List Char) : (trigraphs l).count '\n' = l.count '\n' :=
  trigraphs.induct (motive := fun l => (trigraphs l).count '\n' = l.count '\n')
    (fun c w d h ih =>
      have hcd := trigraph?_ne_nl h
      by simp [trigraphs_qq_of_some h, ih, hcd.left, hcd.right])
    (fun _ _ h ih => by simp [trigraphs_qq_of_none h, ih, List.count_cons])
    (fun c w h ih => by simp [trigraphs.eq_2 c w h, ih, List.count_cons])
    (congrArg (List.count '\n') trigraphs_nil) l

/-! ## Before a position in the file -/

namespace Utf8.Cursor

variable {s : Source}

/-- UTF-8 encoding is one-to-one. -/
public
theorem utf8Encode_inj {l m : List Char} (h : l.utf8Encode = m.utf8Encode) : l = m :=
  String.ofList_inj.mp $ String.toByteArray_inj.mp $
    calc (String.ofList l).toByteArray
     _ = l.utf8Encode := String.toByteArray_ofList
     _ = m.utf8Encode := h
     _ = (String.ofList m).toByteArray := String.toByteArray_ofList.symm

/-- The characters before a cursor: the file's bytes before its offset, decoded. -/
public
theorem before (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.utf8Encode = s.bytes.extract 0 c.pos.toNat :=
  have hb₀ : (toList (start s)).utf8Encode = s.bytes := utf8Encode_toList_start s
  have hb : (String.ofList (toList (start s))).toByteArray = s.bytes :=
    String.toByteArray_ofList.trans hb₀
  have hv : (String.Pos.Raw.mk c.pos.toNat).IsValid (String.ofList (toList (start s))) :=
    String.Pos.Raw.isValid_iff_isValidUTF8_extract_utf8ByteSize.mpr
      ⟨by simp [String.Pos.Raw.le_iff, ← String.size_toByteArray, hb₀, c.pos_le],
        by simpa [hb₀, ← String.size_toByteArray] using c.rest⟩
  let ⟨_, pre, hpre⟩ := String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mp hv
  have hpre : s.bytes.extract 0 c.pos.toNat = pre.utf8Encode := hb ▸ hpre
  have :=
    calc (toList (start s)).utf8Encode
     _ = s.bytes := hb₀
     _ = s.bytes.extract 0 s.bytes.size := ByteArray.extract_zero_size.symm
     _ = s.bytes.extract 0 c.pos.toNat ++ s.bytes.extract c.pos.toNat s.bytes.size :=
      ByteArray.extract_eq_extract_append_extract c.pos.toNat (Nat.zero_le _) c.pos_le
     _ = pre.utf8Encode ++ (toList c).utf8Encode := congr (congrArg HAppend.hAppend hpre) (utf8Encode_toList c).symm
     _ = (pre ++ toList c).utf8Encode := (List.utf8Encode_append ..).symm
  ⟨pre, utf8Encode_inj this, hpre.symm⟩

/-- **Before any cursor, the characters read have as many new-lines as the bytes before its
offset have bytes 10.** With `count_trigraphs`, these are the new-lines phase 1 read. -/
public
theorem newLines (c : Cursor s) :
    ∃ pre : List Char, toList (start s) = pre ++ toList c ∧
      pre.count '\n' = (s.bytes.data.toList.take c.pos.toNat).count 10 :=
  let ⟨pre, e, he⟩ := before c
  ⟨pre, e, (count_utf8Encode pre).symm.trans $ (congrArg (·.data.toList.count 10) he).trans (by simp)⟩

end Utf8.Cursor

/-! ## Positions are places in the file -/

namespace FiniteStream

namespace Phase2

variable {s : Utf8.Source}

/-- **The characters at a position of phases 1 and 2 are the file's bytes from its byte offset on**,
decoded, with trigraph sequences replaced and lines spliced. -/
public
theorem toList_eq_bytes (p : Phase2 s) :
    ∃ m : List Char, m.utf8Encode = s.bytes.extract (byteOffset p).toNat s.bytes.size ∧
      toList p = splices (trigraphs m) :=
  ⟨toList p.inner.inner, Utf8.Cursor.utf8Encode_toList _, rfl⟩

/-- **The line of a position**: the characters decoded before it, with trigraph sequences replaced
(which changes no new-line), have as many new-lines as there are new-line bytes before its byte
offset, which is what `LineCounter` counts. -/
public
theorem newLines (p : Phase2 s) :
    ∃ pre : List Char, toList (Utf8.Cursor.start s) = pre ++ toList p.inner.inner ∧
      (trigraphs pre).count '\n' = (s.bytes.data.toList.take (byteOffset p).toNat).count 10 :=
  let ⟨pre, e, h⟩ := Utf8.Cursor.newLines p.inner.inner
  ⟨pre, e, (count_trigraphs pre).trans h⟩

/-- The physical line of a position, from 0: the new-line bytes before it. -/
@[expose]
public
def line (p : Phase2 s) : Nat := (s.bytes.data.toList.take (byteOffset p).toNat).count 10

end Phase2

/-! ## Reading moves forward in the file -/

section
variable {ρ : Type} [FiniteStream ρ Char] {f : ρ → Nat}

/-- What grows with each character read from `ρ` grows with each read through `Trigraphs`. -/
theorem Trigraphs.lt_of_next? (hf : ∀ {p c q}, FiniteStream.next? p = some (c, q) → f p < f q)
    {t u : Trigraphs ρ} {c} (h : t.next? = some (c, u)) : f t.inner < f u.inner :=
  match e : FiniteStream.next? t.inner with
  | none => nomatch (next?_of_none e).symm.trans h
  | some (d, v) =>
    if hd : d = '?' then by
      cases (next?_of_question (hd ▸ e)).symm.trans h
      exact question.fun_cases_unfolding v (fun q => f t.inner < f q.snd.inner)
        (fun _ => hf e) (fun _ _ _ => hf e)
        (fun _ _ _ hv _ _ ht => Nat.lt_trans (hf e) $ Nat.lt_trans (hf ht) (hf hv))
        (fun _ _ _ _ _ _ => hf e) (fun _ _ _ _ => hf e)
    else by cases (next?_of_ne e hd).symm.trans h; exact hf e

theorem Splices.le_backslash (hf : ∀ {p c q}, FiniteStream.next? p = some (c, q) → f p < f q) :
    ∀ (t : ρ) {c u}, backslash t = some (c, u) → f t ≤ f u.inner :=
  backslash.induct_unfolding (fun t r => ∀ {c u}, r = some (c, u) → f t ≤ f u.inner)
    (fun _ _ _ _ => nofun)
    (fun _ _ _ hx hu ih _ _ h => Nat.le_of_lt $ Nat.lt_of_lt_of_le (Nat.lt_trans (hf hx) (hf hu)) (ih h))
    (fun _ _ _ _ hu _ hx _ _ h => by cases h; exact Nat.le_of_lt $ Nat.lt_trans (hf hx) (hf hu))
    (fun _ _ _ _ _ _ _ h => by cases h; exact Nat.le_refl _)
    (fun _ _ _ _ h => by cases h; exact Nat.le_refl _)

theorem Splices.lt_of_next? (hf : ∀ {p c q}, FiniteStream.next? p = some (c, q) → f p < f q)
    {t u : Splices ρ} {c} (h : t.next? = some (c, u)) : f t.inner < f u.inner :=
  match e : FiniteStream.next? t.inner with
  | none => nomatch (next?_of_none e).symm.trans h
  | some (d, v) =>
    if hd : d = '\\' then
      Nat.lt_of_lt_of_le (hf e) $ le_backslash hf v $ (next?_of_backslash (hd ▸ e)).symm.trans h
    else by cases (next?_of_ne e hd).symm.trans h; exact hf e

end

namespace Phase2

variable {s : Utf8.Source}

/-- Each character read ends further on in the file than it starts. -/
public
theorem byteOffset_lt {p q : Phase2 s} {c} (h : FiniteStream.next? p = some (c, q)) :
    (byteOffset p).toNat < (byteOffset q).toNat :=
  let cursor {c d : Utf8.Cursor s} {ch : Char} (h : FiniteStream.next? c = some (ch, d)) : c.pos.toNat < d.pos.toNat :=
    (Utf8.Cursor.next?_eq_some h).right ▸ Nat.lt_add_of_pos_right ch.utf8Size_pos
  Splices.lt_of_next? (f := fun t : Trigraphs (Utf8.Cursor s) => t.inner.pos.toNat)
    (Trigraphs.lt_of_next? (f := fun c : Utf8.Cursor s => c.pos.toNat) cursor) h

theorem byteOffset_drop : ∀ (n : Nat) (p : Phase2 s), byteOffset p ≤ byteOffset (drop p n)
  | 0, _ => USize.le_refl _
  | n + 1, p => match e : FiniteStream.next? p with
    | none => (drop_of_none e (n + 1)).symm ▸ USize.le_refl _
    | some (_, q) => drop_succ_of_next? e n ▸
      USize.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_lt (byteOffset_lt e)) $ USize.le_iff_toNat_le.mp $ byteOffset_drop n q)

/-- A position further on in the stream is not before it in the file. -/
public
theorem byteOffset_after {p : Phase2 s} (q : Pos p) : byteOffset p ≤ byteOffset q.after :=
  q.after_eq ▸ byteOffset_drop ..

end Phase2

/-! ## The lines that phase 3 gives -/

namespace Phase3

variable {s : Utf8.Source}

theorem elim_ind {α : Type} {header} {q : Phase2 s} {x? : Option (Element header q)} {stop : x? = none → α} {found} (P : α → Prop)
    (hs : ∀ h, P (stop h)) (hf : ∀ kind after n hx, P (found kind after n hx)) : P (Element.elim x? stop found) :=
  match x? with
  | none => hs rfl
  | some _ => hf ..

theorem elim_rel {α β : Type} {header} {q : Phase2 s} {x? : Option (Element header q)} {stop : x? = none → α} {found}
    {stop' : x? = none → β} {found'} (R : α → β → Prop) (hs : ∀ h, R (stop h) (stop' h))
    (hf : ∀ kind after n hx, R (found kind after n hx) (found' kind after n hx)) :
    R (Element.elim x? stop found) (Element.elim x? stop' found') :=
  match x? with
  | none => hs rfl
  | some _ => hf ..

theorem le_after {header} {p q : Phase2 s} {n m kind} {after : Phase2 s} {x? : Option (Element header q)}
    (hs : IsLexeme WhiteSpaces p q n) (hx : Element.Found x? kind after m) : byteOffset p ≤ byteOffset q ∧ byteOffset q ≤ byteOffset after :=
  ⟨match q, n, hs with | _, _, .mk w => Phase2.byteOffset_after w.toPos,
    match kind, after, m, hx with | _, _, _, .mk x => Phase2.byteOffset_after x.toPos⟩

/-- A report whose lines are right: the lines of the file, and for each undefined behavior the
new-line bytes before it. -/
public
structure Lines (s : Utf8.Source) (st : Stats) : Prop where
  lines_eq : st.lines = s.bytes.data.toList.count 10
  undefined : ∀ x ∈ st.undefined, x.fst = (s.bytes.data.toList.take x.snd.fst).count 10

theorem mem_push {l i : Nat} {x} (bs : List Behavior) : ∀ {ubs : Array (Nat × Nat × Behavior)},
    x ∈ bs.foldl (init := ubs) (fun acc b => acc.push (l, i, b)) → x ∈ ubs ∨ x.fst = l ∧ x.snd.fst = i := by
  induction bs with
  | nil => exact .inl
  | cons b bs ih =>
    intro ubs h
    rcases ih h with h | h
    · rcases Array.mem_push.mp h with h | rfl
      · exact .inl h
      · exact .inr ⟨rfl, rfl⟩
    · exact .inr h

theorem lines_count [I : Phase3 (Phase2 s)] (d : Directive) (lc : LineCounter) (p : Phase2 s)
    (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) (hc : lc.Holds s.bytes) (hle : lc.offset ≤ byteOffset p)
    (hu : ∀ x ∈ ubs, x.fst = (s.bytes.data.toList.take x.snd.fst).count 10) :
    Lines s (count s.bytes d lc p spaces tokens comments ubs) := by
  have hend {spaces} : Lines s { lines := (lc.advance s.bytes s.bytes.usize).line, spaces, tokens, comments, undefined := ubs } := {
    lines_eq := by
      have hp : byteOffset p ≤ s.bytes.usize := USize.le_iff_toNat_le.mpr $
        ByteArray.toNat_usize_of_lt s.small ▸ p.inner.inner.pos_le
      exact (LineCounter.advance_line s.small hc (USize.le_trans hle hp)).trans $ congrArg (List.count 10) $
        List.take_of_length_le $ Nat.le_of_eq (ByteArray.toNat_usize_of_lt s.small).symm
    undefined := hu
  }
  rw [count, run.eq_def]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  rw [I.space_eq _ w]
  dsimp only
  rw [I.element_eq, I.element_eq]
  have next {kind after k} {header d : _} {spaces tokens comments} (hx : Element.Found (element? header w.after) kind after k) :
      Lines s (match kind.undefined header w.after k with
        | [] => count s.bytes d lc after spaces tokens comments ubs
        | xubs =>
          let lc := lc.advance s.bytes (byteOffset w.after)
          count s.bytes d lc after spaces tokens comments $
            xubs.foldl (init := ubs) fun acc b => acc.push (lc.line, (byteOffset w.after).toNat, b)) := by
    have := step_shorter (.mk w) hx
    have ⟨h₁, h₂⟩ := le_after (.mk w) hx
    split
    · exact lines_count _ _ _ _ _ _ _ hc (USize.le_trans hle (USize.le_trans h₁ h₂)) hu
    · have hc := LineCounter.advance_line s.small hc (USize.le_trans hle h₁)
      exact lines_count _ _ _ _ _ _ _ hc h₂ fun x hx => (mem_push _ hx).elim (hu x) fun ⟨e₁, e₂⟩ => e₁ ▸ e₂ ▸ hc
  split <;> exact elim_ind (Lines s ·) (fun _ => hend) fun _ _ _ hx => next hx
termination_by (toList p).length

/-- **A counter that moves on gives each piece its line**: `withLine` is the same as counting the
new-line bytes before each piece from the start of the file. -/
theorem run_withLine {m : Type → Type} [Monad m] [LawfulMonad m] [I : Phase3 (Phase2 s)] (emit : Nat → Event (Phase2 s) → m Unit)
    (d : Directive) (lc : LineCounter) (p : Phase2 s) (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior))
    (c : LineCounter) (hc : c.Holds s.bytes) (hle : c.offset ≤ byteOffset p) :
    (run s.bytes (withLine s.bytes emit) d lc p spaces tokens comments ubs).run' c =
      run s.bytes (fun e => emit e.start.line e) d lc p spaces tokens comments ubs := by
  rw [run.eq_def, run.eq_def]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  rw [I.space_eq _ w, I.space_eq _ w]
  dsimp only
  rw [I.element_eq, I.element_eq, I.element_eq, I.element_eq]
  have emits {α} (e : Event (Phase2 s)) (k : Unit → StateT LineCounter m α) {c : LineCounter} (hc : c.Holds s.bytes)
      (hle : c.offset ≤ byteOffset e.start) :
      (withLine s.bytes emit e >>= k).run' c = emit e.start.line e >>= fun _ => (k ()).run' (c.advance s.bytes (byteOffset e.start)) := by
    have hl : (c.advance s.bytes (byteOffset e.start)).line = e.start.line := LineCounter.advance_line s.small hc hle
    simp [withLine, StateT.run', hl, bind, StateT.bind]
  have hw : byteOffset p ≤ byteOffset w.after := Phase2.byteOffset_after w.toPos
  split
  case' isTrue => replace hle := USize.le_trans hle hw
  case' isFalse =>
    refine (emits { kind? := none, start := p, after := w.after, length := w.offset } _ hc hle).trans $
      congrArg (emit _ _ >>= ·) $ funext fun _ => ?_
    replace hc := LineCounter.advance_line s.small hc hle
    replace hle := hw
  all_goals
    exact elim_rel (fun (x : StateT LineCounter m Stats) y => x.run' _ = y)
      (fun _ => by simp [StateT.run', pure, StateT.pure]) fun kind after k hx =>
      (emits { kind? := some kind, start := w.after, after, length := k } _ hc hle).trans $
        congrArg (emit _ _ >>= ·) $ funext fun _ => by
          have := step_shorter (.mk w) hx
          have hc := LineCounter.advance_line s.small hc hle
          split <;> exact run_withLine emit _ _ _ _ _ _ _ _ hc (le_after (.mk w) hx).right
termination_by (toList p).length

end Phase3

end FiniteStream

namespace Utf8.Source

open FiniteStream

/-- **Every line reported is right**: how many lines a file has, and the line of each undefined
behavior. -/
public
theorem lines_count (s : Utf8.Source) (model : Bool) : Phase3.Lines s (s.count model) :=
  have hu : ∀ x ∈ s.phase2Undefined, x.fst = (s.bytes.data.toList.take x.snd.fst).count 10 := fun x hx => by
    rw [phase2Undefined] at hx
    split at hx
    · cases Array.mem_singleton.mp hx
      exact (LineCounter.advance_line s.small (LineCounter.holds_start _) (USize.le_iff_toNat_le.mpr $ Nat.zero_le _)).trans $
        congrArg (fun n => (s.bytes.data.toList.take n).count 10) s.toSmall.toNat_usize
    · exact nomatch hx
  match model with
  | true => show Phase3.Lines s (@Phase3.count ..) from
    Phase3.lines_count (I := Phase2.model) _ _ _ _ _ _ _ (LineCounter.holds_start _) (USize.le_refl _) hu
  | false => Phase3.lines_count _ _ _ _ _ _ _ (LineCounter.holds_start _) (USize.le_refl _) hu

/-- **Every line given to `emit` is right**: a piece of phase 3 comes with the line of its start. -/
public
theorem phase3_withLine {m : Type → Type} [Monad m] [LawfulMonad m] (s : Utf8.Source)
    (emit : Nat → Phase3.Event (Phase2 s) → m Unit) :
    ∀ model, (s.phase3 model (Phase3.withLine s.bytes emit)).run' {} = s.phase3 model fun e => emit e.start.line e
  | true => Phase3.run_withLine (I := Phase2.model) _ _ _ _ _ _ _ _ _ (LineCounter.holds_start _) (USize.le_refl _)
  | false => Phase3.run_withLine _ _ _ _ _ _ _ _ _ (LineCounter.holds_start _) (USize.le_refl _)

end Utf8.Source
