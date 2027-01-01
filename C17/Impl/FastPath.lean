module

public import C17.Impl.FastPath.Munch
public import C17.Impl.Scanner
import C17.Impl.Scanner.Cases

/-! # The fast path: phase 3 over plain bytes

Most bytes of a C source file are *plain* (`Plain.isPlain`): ASCII, but neither `?`, which may
start a trigraph sequence, nor `\`, which may start a line splice or a universal character name.
Over a plain byte the stream of phases 1 and 2 (`Phase2`) yields the byte as a character and moves
one byte on (`Phase2.next?_plain`): no decoding, no lookahead. So white space, comments,
identifiers, preprocessing numbers, literals and punctuators of plain bytes can be read a byte at a
time, when the byte after them is plain too, or the end. What such a reader reads is a `Span`, and
spans compose.

Each fast reader passes on what it read, a kind, an end and a length, with a proof that it is the
lexeme there (`Element.Found`), and falls back to the verified lexers wherever its condition fails.
So the common case is fast by proof, and the worst case is the verified lexers, by the same proof;
`C17.Proof.Phase3` concludes that `c17scan` prints the same either way. What to fall back on is an
argument (`fast`): `C17.Impl.Model` compiles the verified lexers for these streams, the largest piece
of code in the program, alongside this module, and `C17.Impl.Phase3.Source` puts the two together.

**Panic and allocation discipline** (see `design.md`): all fast readers are total and panic-free
(every byte read carries a proof of `c.pos.toNat < s.bytes.size`), and none allocates; the verified
lexers that they fall back on do. -/

namespace FiniteStream.Phase2

variable {s : Utf8.Source}

/-! ### White space -/

/-- Which branch of the fast path returned: a reader that accepted its lexeme, or, `…Model`, the
verified lexers, after the reader gave up or when no reader starts with the byte (`model`). The
tracepoints of `spaceK` and `elementK` report it. -/
public
inductive Route where
  | space | spaceModel
  | ident | identModel | number | numberModel | string | stringModel | char | charModel
  | solo | punct1 | punct2 | punctModel
  | lineComment | lineCommentModel | blockComment | blockCommentModel | slashModel
  | dot | dotModel | lt | ltModel | model

/-- White space of plain bytes, if the byte after it is plain or the end, or else by `space`; `k` is
given a tracepoint, as in `elementK`. -/
@[inline]
public
def spaceK {α : Type} (space : (p : Phase2 s) → Lexeme WhiteSpaces p) (p : Phase2 s)
    (k : Route → (after : Phase2 s) → (n : Nat) → IsLexeme WhiteSpaces p after n → α) : α :=
  let c := p.inner.inner
  let d := skip Plain.isSpace Plain.plain_of_space c
  withStop d Plain.isPlain
    (fun h => k .space (ofCursor d) (d.pos - c.pos).toNat $ .mk $ lexemeSpan p d _
      (let ⟨w, hs, _⟩ := skip_spec Plain.isSpace Plain.plain_of_space c; ⟨w, hs, hs.toOffset⟩)
      (space_munch c h))
    (fun _ => let t := space p; k .spaceModel t.after t.offset (.mk t))

/-! ### Comments and preprocessing tokens, by their first byte -/

/-- A preprocessing token at a plain byte that starts no comment and no literal is `element?`. -/
theorem found_ppToken {header} (p : Phase2 s) (hlt : p.inner.inner.pos.toNat < s.bytes.size)
    (hp : Plain.isPlain (byte p.inner.inner hlt))
    (hne : Char.ofUInt8 (byte p.inner.inner hlt) ≠ '/' ∧
      Char.ofUInt8 (byte p.inner.inner hlt) ≠ '\'' ∧ Char.ofUInt8 (byte p.inner.inner hlt) ≠ '"')
    (t : Lexeme (PreprocessingToken header) p) : Element.Found (element? header p) .ppToken t.after t.offset :=
  element?_of_ppToken t (toList_plain p.inner.inner hlt hp) hne ▸ .mk (.ppToken t)

/-- The comment or preprocessing token at `p`: comments, identifiers, numbers, literals and
punctuators of plain bytes are read here, by their first byte, and the rest by `elem?`. Each branch
gives `found` the proof that what it read is `element?`'s.

`found` is also given the branch's `Route`: a tracepoint. The instance of `Phase3` drops it, and
specializing `elementK` to that erases the routes, so the program runs the same code as without
them; `c17bench profile` keeps them. -/
@[inline]
public
def elementK {α : Type} (elem? : (header : Bool) → (p : Phase2 s) → Option (Element header p))
    (he : ∀ header p, elem? header p = element? header p)
    (header : Bool) (p : Phase2 s) (stop : element? header p = none → α)
    (found : Route → (kind : Element.Kind) → (after : Phase2 s) → (n : Nat) →
      Element.Found (element? header p) kind after n → α) : α :=
  let model r := Element.elim (elem? header p) (stop $ he header p ▸ ·) fun kind after n h =>
    found r kind after n (he header p ▸ h)
  let c := p.inner.inner
  if h : c.pos < s.usize then
    have hlt := c.lt_of_lt_usize h
    let a := s.bytes.uget c.pos hlt
    -- An identifier: a nondigit, then letters, digits and `_`, up to `identStop`.
    if ha : Plain.isNondigit a then
      have ⟨ha, hq⟩ := Plain.nondigit _ ha
      let d := skip Plain.isIdent Plain.plain_of_ident (past c hlt ha.left)
      withStop d Plain.identStop
        (fun hs => found .ident .ppToken (ofCursor d) (d.pos - c.pos).toNat $
          found_ppToken p hlt ha.left ha.right.left $ lexemeSpan p _ _
            (span_step_skip _ _ c hlt ha.left)
            (run_munch Token.isId c hlt ha hq Plain.ident Plain.ident_stop Token.isId_accept hs))
        (fun _ => model .identModel)
    -- A preprocessing number: a digit, then letters, digits, `_` and `.`, up to `numberStop`.
    else if ha : Plain.isDigit a then
      have ⟨ha, hq⟩ := Plain.digit _ ha
      let d := skip Plain.isNumber Plain.plain_of_number (past c hlt ha.left)
      withStop d Plain.numberStop
        (fun hs => found .number .ppToken (ofCursor d) (d.pos - c.pos).toNat $
          found_ppToken p hlt ha.left ha.right.left $ lexemeSpan p _ _
            (span_step_skip _ _ c hlt ha.left)
            (run_munch Token.isNum c hlt ha hq Plain.number Plain.number_stop Token.isNum_accept hs))
        (fun _ => model .numberModel)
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
          found .string .ppToken (ofCursor d) (d.pos - c.pos).toNat $
            let t := lexemeSpan p d _ hs.left $ quoted_munch _ _ c hlt hp hd hp' fun _ hw _ => string_read ha he hw
            element?_of_ppToken_long t (toList_plain c hlt hp) (Plain.not_slash ha) hs.right ▸ .mk (.ppToken t)
        else model .stringModel
      else model .stringModel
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
          found .char .ppToken (ofCursor d) (d.pos - c.pos).toNat $
            let t := lexemeSpan p d _ hs.left $
              quoted_munch _ _ c hlt hp hd hp' fun _ hw hpos => char_read ha he.left hw
                fun hn => he.right $ USize.toNat_inj.mp $ hpos.trans $ hn ▸ rfl
            element?_of_ppToken_long t (toList_plain c hlt hp) (Plain.not_slash ha) hs.right ▸ .mk (.ppToken t)
        else model .charModel
      else model .charModel
    -- A punctuator that no punctuator continues.
    else if ha : Plain.isSolo a then
      have ⟨ha, hq⟩ := Plain.solo _ ha
      have hs := Span.step c hlt ha.left
      found .solo .ppToken (ofCursor (past c hlt ha.left)) 1 $
        found_ppToken p hlt ha.left ha.right.left $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
          done_munch hs (Token.read_cons hq rfl) fun _ _ _ => ha.not_header
    -- Another punctuator: one byte, two, or else the verified lexers.
    else if hpu : Plain.isPunct a then
      have ⟨ha, hq⟩ := Plain.punct _ hpu
      have hs := Span.step c hlt ha.left
      let c₁ := past c hlt ha.left
      if h₁ : c₁.pos < s.usize then
        have h₁ := c₁.lt_of_lt_usize h₁
        let b := s.bytes.uget c₁.pos h₁
        if hb : Plain.punctStop b then
          found .punct1 .ppToken (ofCursor c₁) 1 $
            found_ppToken p hlt ha.left ha.right.left $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
              punct1_munch hs ha hq $ .inr ⟨h₁, hb⟩
        else if hb : Plain.isPunct2Max a b then
          have ⟨hb, hq⟩ := Plain.punct2 hb
          have hs := Span.step₂ c hlt ha.left h₁ hb
          found .punct2 .ppToken (ofCursor (past c₁ h₁ hb)) 2 $
            found_ppToken p hlt ha.left ha.right.left $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
              done_munch hs hq fun _ _ _ => ha.not_header
        else model .punctModel
      else found .punct1 .ppToken (ofCursor c₁) 1 $
        found_ppToken p hlt ha.left ha.right.left $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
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
            (fun hd => found .lineComment .lineComment (ofCursor d) (d.pos - c.pos).toNat $
              let t := lexemeSpan p d _
                (let ⟨_, hs', _⟩ := skip_spec Plain.isLineChar (Plain.lineChar · · |>.left) c₂
                 ⟨_, hs.trans hs', (hs.trans hs').toOffset⟩)
                (lineComment_munch hs hd)
              element?_of_lineComment t hs.toList_eq ▸ .mk (.lineComment t))
            (fun _ => model .lineCommentModel)
        else if hb : s.bytes.uget c₁.pos h₁ = 0x2A then
          have hp₁ : Plain.isPlain (s.bytes.uget c₁.pos h₁) := Plain.plain_of_eq hb
          let c₂ := past c₁ h₁ hp₁
          have hs : Span c c₂ ['/', '*'] := Span.ofEq₂ c hlt hp h₁ hp₁ ha hb
          let d := skipBlock false c₂
          if hd : d.pos ≠ 0 then
            found .blockComment .blockComment (ofCursor d) (d.pos - c.pos).toNat $
              have ⟨⟨_, hs'⟩, ha⟩ := skipBlock_spec false c₂ hd
              let t := lexemeSpan p d _ ⟨_, hs.trans hs', (hs.trans hs').toOffset⟩
                (hs.toList_eq ▸ ha ▸ BlockComment.munch_afterClose (toList (ofCursor c₂)))
              element?_of_blockComment t hs.toList_eq ▸ .mk (.blockComment t)
          else model .blockCommentModel
        else model .slashModel
      else model .slashModel
    -- `.` alone; `.` before a digit or `.` goes to the verified lexers.
    else if ha : a = 0x2E then
      have ⟨ha, hq⟩ := Plain.dot _ ha
      have hs := Span.step c hlt ha.left
      let c₁ := past c hlt ha.left
      withStop c₁ Plain.dotStop
        (fun h => found .dot .ppToken (ofCursor c₁) 1 $
          found_ppToken p hlt ha.left ha.right.left $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
            token_munch hs (Token.read_cons hq rfl) rfl (fun _ _ _ => ha.not_header) $
              h.imp_right fun ⟨h, hb⟩ => ⟨h, Plain.dot_stop _ hb⟩)
        (fun _ => model .dotModel)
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
          found .lt .ppToken (ofCursor (past c₁ h₁ hb)) 2 $
            found_ppToken (header := false) p hlt hp hne $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
              done_munch hs (Token.read_cons hq $ Token.read_cons hq' rfl) nofun
        else if hb : b = 0x3C then
          have ⟨hb, hq'⟩ := Plain.ltLt _ hb
          have hs := Span.step₂ c hlt hp h₁ hb
          let c₂ := past c₁ h₁ hb
          withStop c₂ Plain.ltLtStop
            (fun h => found .lt .ppToken (ofCursor c₂) 2 $
              found_ppToken (header := false) p hlt hp hne $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
                token_munch hs (Token.read_cons hq $ Token.read_cons hq' rfl) rfl nofun $
                  h.imp_right fun ⟨h, hb⟩ => ⟨h, Plain.ltLt_stop _ hb⟩)
            (fun _ => model .ltModel)
        else if hb : Plain.ltStop b then
          found .lt .ppToken (ofCursor c₁) 1 $
            found_ppToken (header := false) p hlt hp hne $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
              token_munch hs (Token.read_cons hq rfl) rfl nofun $ .inr ⟨h₁, Plain.lt_stop _ hb⟩
        else model .ltModel
      else found .lt .ppToken (ofCursor c₁) 1 $
        found_ppToken (header := false) p hlt hp hne $ lexemeSpan p _ _ ⟨_, hs, rfl⟩ $
          token_munch hs (Token.read_cons hq rfl) rfl nofun $ .inl h₁
    else model .model
  else model .model

/-- `spaceK` without its tracepoints, asked for a result with the proof that it is `k` of the white
space there is: `spaceK` gives whatever type is asked for. -/
@[inline]
public
def spaceSub {α : Type} (space : (p : Phase2 s) → Lexeme WhiteSpaces p) (p : Phase2 s)
    (k : (after : Phase2 s) → (n : Nat) → IsLexeme WhiteSpaces p after n → α) :
    { y : α // ∀ t : Lexeme WhiteSpaces p, y = k t.after t.offset (.mk t) } :=
  spaceK space p fun _ after n h => ⟨k after n h, fun u => match after, n, h with
    | _, _, .mk t => Subsingleton.elim t u ▸ rfl⟩

/-- `elementK` without its tracepoints, with the proof that the result is `element?` taken apart. -/
@[inline]
public
def elementSub {α : Type} (elem? : (header : Bool) → (p : Phase2 s) → Option (Element header p))
    (he : ∀ header p, elem? header p = element? header p) (header : Bool) (p : Phase2 s)
    (stop : element? header p = none → α)
    (found : (kind : Element.Kind) → (after : Phase2 s) → (n : Nat) →
      Element.Found (element? header p) kind after n → α) :
    { y : α // y = Element.elim (element? header p) stop found } :=
  elementK elem? he header p (fun h => ⟨stop h, Element.elim_none h⟩) fun _ kind after n h =>
    ⟨found kind after n h, Element.elim_found h⟩

/-- Phase 3 over phases 1 and 2 by the fast path, which falls back on `space` and `elem?`. -/
@[inline, expose, instance_reducible]
public
def fast (space : (p : Phase2 s) → Lexeme WhiteSpaces p)
    (elem? : (header : Bool) → (p : Phase2 s) → Option (Element header p))
    (he : ∀ header p, elem? header p = element? header p) : Phase3 (Phase2 s) where
  space p k := (spaceSub space p k).val
  space_eq k t := (spaceSub space _ k).property t
  element header p stop found := (elementSub elem? he header p stop found).val
  element_eq header p stop found := (elementSub elem? he header p stop found).property

end FiniteStream.Phase2
