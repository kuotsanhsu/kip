module

public import C17.Impl.Utf8
public import C17.Spec.Splice
public import C17.Spec.Trigraph
import C17.Theory.Phases

/-! # Translation phases 1 and 2 over a file's bytes

The file's bytes are checked as UTF-8 once (`Utf8.Source.check`, which stops at the first byte
that starts no character), then read as one pull-based stream:

* phase 1: `Utf8.Cursor` decodes characters, and `Trigraphs` replaces trigraph sequences;
* phase 2: `Splices` deletes backslash–new-line pairs.

Every layer's positions are the layer below's, down to the byte offset in the file
(`ByteOffset`), so a lexeme's position is also its place in the file, and its physical line is
counted from the bytes (`LineCounter`) — with no map from logical to physical positions to keep. -/

namespace FiniteStream

/-! ## Phase 1: trigraph sequences, see `C17.Spec.Trigraph` -/

/-- A stream with its trigraph sequences replaced. -/
public
structure Trigraphs (ρ : Type) where
  inner : ρ

namespace Trigraphs

variable {ρ : Type} [FiniteStream ρ Char]

/-- What a `?` reads as, given the stream `t` just past it: a trigraph's character, or `?` itself.
It looks two characters ahead. -/
@[inline]
def question (t : ρ) : Char × Trigraphs ρ :=
  match FiniteStream.next? t with
  | none => ('?', ⟨t⟩)
  | some (d, u) =>
    if d = '?' then
      match FiniteStream.next? u with
      | none => ('?', ⟨t⟩)
      | some (e, v) =>
        match trigraph? e with
        | some f => (f, ⟨v⟩)
        | none => ('?', ⟨t⟩)
    else ('?', ⟨t⟩)

/-- The character of `question`. `question` is cut in two halves that are not inlined: every lexer
reads its characters through `next?`, and a copy of the lookahead in each of those reads made most
of the code compiled for the verified lexers; each half returns a scalar, so neither allocates. -/
@[specialize]
def questionChar (t : ρ) : Char := (question t).fst

/-- The stream after `question`: see `questionChar`. -/
@[specialize]
def questionRest (t : ρ) : Trigraphs ρ := (question t).snd

/-- The next character: one comparison, unless it is a `?`. -/
@[inline]
public
def next? (s : Trigraphs ρ) : Option (Char × Trigraphs ρ) :=
  match FiniteStream.next? s.inner with
  | none => none
  | some (c, t) => if c = '?' then some (questionChar t, questionRest t) else some (c, ⟨t⟩)

public
theorem next?_of_none {s : Trigraphs ρ} (h : FiniteStream.next? s.inner = none) :
    s.next? = none := by
  simp [next?, h]

/-- A character other than `?` is read as it is. -/
public
theorem next?_of_ne {s : Trigraphs ρ} {c : Char} {t : ρ}
    (h : FiniteStream.next? s.inner = some (c, t)) (hc : c ≠ '?') : s.next? = some (c, ⟨t⟩) := by
  simp [next?, h, hc]

/-- A `?` is read by `question`. -/
theorem next?_of_question {s : Trigraphs ρ} {t : ρ} (h : FiniteStream.next? s.inner = some ('?', t)) :
    s.next? = some (questionChar t, questionRest t) := by
  simp [next?, h]

/-- `question` reads what trigraph replacement makes of a `?` and the characters after it. -/
theorem question_eq (t : ρ) :
    trigraphs ('?' :: toList t) = questionChar t :: trigraphs (toList (questionRest t).inner) :=
  question.fun_cases_unfolding t (fun q => trigraphs ('?' :: toList t) = q.fst :: trigraphs (toList q.snd.inner))
    (fun h => next?_eq_none.mp h ▸ trigraphs.eq_2 '?' [] nofun)
    (fun _ hv ht => (toList_of_next? ht).trans (congrArg _ (next?_eq_none.mp hv)) ▸
      trigraphs.eq_2 '?' ['?'] fun _ _ _ e => nomatch (List.cons.inj e).right)
    (fun _ _ _ hv _ h ht => (toList_of_next? ht).trans (congrArg _ (toList_of_next? hv)) ▸ trigraphs_qq_of_some h)
    (fun _ _ _ hv h ht => (toList_of_next? ht).trans (congrArg _ (toList_of_next? hv)) ▸ trigraphs_qq_of_none h)
    (fun _ _ ht hd => toList_of_next? ht ▸ trigraphs_q_of_ne hd)

public
instance : FiniteStream (Trigraphs ρ) Char where
  next?
  toList s := trigraphs (toList s.inner)
  toList_eq s := match h₁ : FiniteStream.next? s.inner with
    | none => by simp [next?_of_none h₁, next?_eq_none.mp h₁]
    | some (c, t) =>
      if hc : c = '?' then by simp [next?_of_question (hc ▸ h₁), toList_of_next? h₁, hc, question_eq]
      else by simp [next?_of_ne h₁ hc, toList_of_next? h₁, trigraphs_of_ne hc]

end Trigraphs

/-! ## Phase 2: line splicing, see `C17.Spec.Splice` -/

/-- A stream with its splices deleted. -/
public
structure Splices (ρ : Type) where
  inner : ρ

namespace Splices

variable {ρ : Type} [FiniteStream ρ Char]

/-- What follows a backslash, given the stream `t` just past it: rare, so not inlined. -/
@[specialize]
def backslash (t : ρ) : Option (Char × Splices ρ) :=
  match _h : FiniteStream.next? t with
  | some (d, u) =>
    if d = '\n' then
      match _h' : FiniteStream.next? u with
      | none => none
      | some (c, v) => if c = '\\' then backslash v else some (c, ⟨v⟩)
    else some ('\\', ⟨t⟩)
  | none => some ('\\', ⟨t⟩)
termination_by (toList t).length
decreasing_by exact Nat.lt_trans (length_lt _h') (length_lt _h)

/-- Whether the stream `t`, just past a backslash, goes on with a new-line: whether the backslash
starts a splice. Not inlined, and it returns a `Bool`, so nothing is allocated: most backslashes
start escape sequences, and `backslash`'s pair would be allocated at each. -/
@[specialize]
def startsSplice (t : ρ) : Bool :=
  match FiniteStream.next? t with
  | some (d, _) => d == '\n'
  | none => false

/-- Where no splice starts, a backslash is read as itself. -/
theorem backslash_of_not_splice {t : ρ} (h : startsSplice t = false) :
    backslash t = some ('\\', ⟨t⟩) := by
  rw [backslash]; split <;> simp_all [startsSplice]

/-- The next character: one comparison, unless it is a backslash; then one call, and `backslash`
only where a splice starts. -/
@[inline]
public
def next? (s : Splices ρ) : Option (Char × Splices ρ) :=
  match FiniteStream.next? s.inner with
  | none => none
  | some (c, t) =>
    if c = '\\' then (if startsSplice t then backslash t else some ('\\', ⟨t⟩))
    else some (c, ⟨t⟩)

theorem next?_backslash (t : ρ) :
    (if startsSplice t then backslash t else some ('\\', ⟨t⟩)) = backslash t :=
  match h : startsSplice t with
  | true => rfl
  | false => (backslash_of_not_splice h).symm

public
theorem next?_of_none {s : Splices ρ} (h : FiniteStream.next? s.inner = none) :
    s.next? = none := by
  simp [next?, h]

/-- A character other than a backslash is read as it is. -/
public
theorem next?_of_ne {s : Splices ρ} {c : Char} {t : ρ}
    (h : FiniteStream.next? s.inner = some (c, t)) (hc : c ≠ '\\') : s.next? = some (c, ⟨t⟩) := by
  simp [next?, h, hc]

theorem backslash_eq : ∀ (t : ρ),
    splices ('\\' :: toList t) =
      (backslash t).elim [] (fun p => p.fst :: splices (toList p.snd.inner)) :=
  let f l := splices ('\\' :: l)
  let m l := splices ('\\' :: l) = '\\' :: splices l
  backslash.induct_unfolding (motive := fun t r =>
      f (toList t) = r.elim [] (fun p : Char × Splices ρ => p.fst :: splices (toList p.snd.inner)))
    (fun _ _ hu hx => (congrArg f (toList_of_next? hx)).trans $
      congrArg (fun l => splices ('\\' :: '\n' :: l)) (next?_eq_none.mp hu))
    (fun x _ v hx hu ih =>
      calc f (toList x)
       _ = f ('\n' :: '\\' :: toList v) := congrArg f ((toList_of_next? hx).trans (congrArg _ (toList_of_next? hu)))
       _ = f (toList v) := splices.eq_1 _
       _ = (backslash v).elim [] (fun p => p.fst :: splices (toList p.snd.inner)) := ih)
    (fun x _ c v hu hc hx =>
      calc f (toList x)
       _ = f ('\n' :: c :: toList v) := congrArg f ((toList_of_next? hx).trans (congrArg _ (toList_of_next? hu)))
       _ = splices (c :: toList v) := splices.eq_1 _
       _ = c :: splices (toList v) := splices_of_ne hc)
    (fun _ _ _ hx hd => (toList_of_next? hx).symm.subst (motive := m) (splices_bs_of_ne hd))
    (fun _ hx => (next?_eq_none.mp hx).symm.subst (motive := m) rfl)

/-- A backslash is read by `backslash`. -/
theorem next?_of_backslash {s : Splices ρ} {t : ρ} (h : FiniteStream.next? s.inner = some ('\\', t)) :
    s.next? = backslash t := by
  simp [next?, h, next?_backslash]

public
instance : FiniteStream (Splices ρ) Char where
  next?
  toList s := splices (toList s.inner)
  toList_eq s := match h₁ : FiniteStream.next? s.inner with
    | none => by simp [next?_of_none h₁, next?_eq_none.mp h₁]
    | some (c, t) =>
      if hc : c = '\\' then by simp [next?_of_backslash (hc ▸ h₁), toList_of_next? h₁, hc, backslash_eq]
      else by simp [next?_of_ne h₁ hc, toList_of_next? h₁, splices_of_ne hc]

end Splices

/-! ## The stream -/

/-- Streams that know their offset in the file's bytes. -/
public
class ByteOffset (ρ : Type) where
  byteOffset : ρ → USize

export ByteOffset (byteOffset)

public
instance {s : Utf8.Source} : ByteOffset (Utf8.Cursor s) := ⟨Utf8.Cursor.pos⟩
public
instance {ρ} [ByteOffset ρ] : ByteOffset (Trigraphs ρ) := ⟨fun t => byteOffset t.inner⟩
public
instance {ρ} [ByteOffset ρ] : ByteOffset (Splices ρ) := ⟨fun t => byteOffset t.inner⟩

/-- Phases 1 and 2 over a validated source. -/
public
abbrev Phase2 (s : Utf8.Source) := Splices (Trigraphs (Utf8.Cursor s))

@[expose, inline]
public
def Phase2.start (s : Utf8.Source) : Phase2 s := ⟨⟨.start s⟩⟩

public
theorem Phase2.toList_start (s : Utf8.Source) :
    toList (Phase2.start s) = splices (trigraphs (toList (Utf8.Cursor.start s))) := rfl

end FiniteStream
