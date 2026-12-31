module

public import C17.Data.Option
public import C17.Data.Prod

/-! # Finite streams

A `Std.Stream` whose contents are a finite list, and positions in it that count what was read. -/

public
class FiniteStream.{u, v} (ρ : Type u) (γ : outParam (Type v)) extends Std.Stream ρ γ where
  toList : ρ → List γ
  toList_eq s : toList s = (next? s).elim [] fun p => p.fst :: toList p.snd

public
instance {γ} : FiniteStream (List γ) γ where
  next? | [] => none | c :: cs => some (c, cs)
  toList := id
  toList_eq | [] | _ :: _ => rfl

namespace FiniteStream

export Std.Stream (next?)
variable {ρ γ} [FiniteStream ρ γ] {s t : ρ} {c : γ}

/-- What a step reads is the first element. -/
public
theorem toList_of_next? (h : next? s = some (c, t)) : toList s = c :: toList t :=
  (toList_eq s).trans (h.symm.rec rfl)

/-- A step shortens the stream. -/
public
theorem length_lt (h : next? s = some (c, t)) : (toList t).length < (toList s).length :=
  (toList_of_next? h).symm.rec Nat.le.refl

public
theorem next?_eq_none : next? s = none ↔ toList s = [] where
  mp h := (toList_eq s).trans (h.symm.rec rfl)
  mpr h := match next? s, (toList_eq s).symm.trans h with | none, _ => rfl

public
theorem next?_eq_some {w} (h : toList s = c :: w) : ∃ t, next? s = some (c, t) ∧ toList t = w :=
  match next? s, (toList_eq s).symm.trans h with
  | some (_, t), h => match List.cons.inj h with | ⟨rfl, h⟩ => ⟨t, rfl, h⟩

-- Loops over a stream match on `next? s`, binding `(c, t)`: through `Option.elim` and projections,
-- the compiler would box the character and the stream in each step.

/-- The first `n` elements of `s`, read one at a time. -/
public
def read (s : ρ) : Nat → List γ
  | n + 1 =>
    match next? s with
    | some (c, t) => c :: read t n
    | none => []
  | 0 => []

/-- Whether one of the first `n` elements of `s` satisfies `f`, read one at a time, nothing
built. -/
@[specialize]
public
def any (s : ρ) (f : γ → Bool) : Nat → Bool
  | n + 1 =>
    match next? s with
    | some (c, t) => f c || any t f n
    | none => false
  | 0 => false

public
theorem any_eq (s : ρ) (f : γ → Bool) : ∀ n, any s f n = (read s n).any f
  | 0 => rfl
  | n + 1 => match (motive := ∀ o : Option (γ × ρ),
        (match o with | some (c, t) => f c || any t f n | none => false) =
          (match o with | some (c, t) => c :: read t n | none => []).any f) next? s with
    | some (c, t) => congrArg (f c).or (any_eq t f n)
    | none => rfl

/-- Whether the first `n` elements of `s` are `w`, compared one at a time, nothing built. -/
@[specialize]
public
def isWord [BEq γ] (s : ρ) : Nat → List γ → Bool
  | n + 1, d :: w =>
    match next? s with
    | some (c, t) => c == d && isWord t n w
    | none => false
  | 0, [] => true
  | _, _ => false

public
theorem isWord_iff [BEq γ] [LawfulBEq γ] : ∀ {s : ρ} {n} {w : List γ}, n ≤ (toList s).length →
    (isWord s n w ↔ read s n = w)
  | s, n + 1, w, h => by
    match e : next? s with
    | none => simp [next?_eq_none.mp e] at h
    | some (c, t) =>
      have h : n ≤ (toList t).length := by simpa [toList_of_next? e] using h
      cases w <;> simp [isWord, read, e, isWord_iff h]
  | _, 0, [], _ | _, 0, _ :: _, _ => by simp [isWord, read]

/-- `s` after `n` steps, or at its end: where a lexer that read `n` elements stands. -/
@[expose]
public
def drop (s : ρ) : Nat → ρ
  | n + 1 =>
    match next? s with
    | some (_, t) => drop t n
    | none => s
  | 0 => s

theorem drop_of_none (h : next? s = none) : ∀ n, drop s n = s
  | 0 => rfl
  | n + 1 => match (motive := ∀ o : Option (γ × ρ), o = none →
        (match o with | some (_, t) => drop t n | none => s) = s) next? s, h with
    | none, _ => rfl

public
theorem drop_succ_of_next? (h : next? s = some (c, t)) (n : Nat) : drop s (n + 1) = drop t n :=
  match (motive := ∀ o : Option (γ × ρ), o = some (c, t) →
      (match o with | some (_, t) => drop t n | none => s) = drop t n) next? s, h with
  | _, rfl => rfl

public
theorem drop_add (s : ρ) : ∀ m n, drop s (m + n) = drop (drop s m) n
  | 0, n => congrArg (drop s) n.zero_add
  | m + 1, n => (congrArg (drop s) (m.add_right_comm 1 n)).trans $
    match (motive := ∀ o : Option (γ × ρ), next? s = o →
        (match o with | some (_, t) => drop t (m + n) | none => s) =
          drop (match o with | some (_, t) => drop t m | none => s) n) next? s, rfl with
    | some (_, t), _ => drop_add t m n
    | none, h => (drop_of_none h n).symm

public
theorem drop_succ {n} (h : next? (drop s n) = some (c, t)) : drop s (n + 1) = t :=
  (drop_add s n 1).trans $
    match (motive := ∀ o : Option (γ × ρ), o = some (c, t) →
        (match o with | some (_, t) => drop t 0 | none => drop s n) = t) next? (drop s n), h with
    | _, rfl => rfl

/-- The stream after `k` steps holds what is left of the list after `k`. -/
public
theorem toList_drop (s : ρ) : ∀ k, toList (drop s k) = (toList s).drop k
  | 0 => rfl
  | k + 1 => match (motive := ∀ o : Option (γ × ρ), next? s = o →
        toList (match o with | some (_, t) => drop t k | none => s) = (toList s).drop (k + 1))
      next? s, rfl with
    | some (_, t), h =>
      (toList_drop t k).trans (congrArg (List.drop (k + 1)) (toList_of_next? h)).symm
    | none, h => next?_eq_none.mp h ▸ rfl

public
theorem read_eq (s : ρ) : ∀ n, read s n = (toList s).take n
  | 0 => rfl
  | n + 1 => (match (motive := ∀ o : Option (γ × ρ),
        (match o with | some (c, t) => c :: read t n | none => []) =
          (o.elim [] fun p => p.fst :: toList p.snd).take (n + 1)) next? s with
    | some (c, t) => congrArg (c :: ·) (read_eq t n)
    | none => rfl).trans (congrArg (List.take (n + 1)) (toList_eq s).symm)

recall String.Slice.Pos
/-- A position in the stream from `origin`: the stream after it, and the count of elements read to
get there. -/
public
structure Pos (origin : ρ) where
  after : ρ
  offset : Nat
  offset_le : offset ≤ (toList origin).length
  drop_offset : (toList origin).drop offset = toList after
  /-- The position is the one `offset` steps from `origin`: so a position is its offset. -/
  after_eq : drop origin offset = after

namespace Pos

@[expose]
public
def startPos (origin : ρ) : Pos origin := ⟨origin, 0, Nat.zero_le _, rfl, rfl⟩

variable {origin : ρ}

public
theorem length_after (p : Pos origin) : (toList p.after).length = (toList origin).length - p.offset :=
  (congrArg List.length p.drop_offset).symm.trans List.length_drop

/-- A position is its offset. -/
public
theorem ext : ∀ {p q : Pos origin}, p.offset = q.offset → p = q
  | {after_eq := rfl, ..}, {after_eq := rfl, ..}, rfl => rfl

/-- One step from `p`, given what the stream after `p` steps to. -/
@[inline]
def nextOf (p : Pos origin) : ∀ o, FiniteStream.next? p.after = o → Option (γ × Pos origin)
  | none, _ => none
  | some (c, s), e =>
    have :=
      calc (toList origin).drop p.offset
       _ = toList p.after := p.drop_offset
       _ = c :: toList s := toList_of_next? e
    some {
      fst := c
      snd := {
        after := s
        offset := p.offset + 1
        offset_le := Nat.lt_of_not_le fun hle => nomatch this.symm.trans (List.drop_eq_nil_of_le hle)
        drop_offset := List.drop_add_one_eq_tail_drop.trans (congrArg List.tail this)
        after_eq := drop_succ (p.after_eq ▸ e)
      }
    }

@[inline]
public
def next? (p : Pos origin) : Option (γ × Pos origin) := p.nextOf (FiniteStream.next? p.after) rfl

variable {p : Pos origin}

theorem map_nextOf {o e} : (p.nextOf o e).map (Prod.map₂ after) = o :=
  match o with | none | some _ => rfl

public
theorem map_next? : p.next?.map (Prod.map₂ after) = FiniteStream.next? p.after :=
  map_nextOf

theorem nextOf_eq {c q} : ∀ {o e}, p.nextOf o e = some (c, q) →
    q.offset = p.offset + 1 ∧ FiniteStream.next? p.after = some (c, q.after)
  | some _, e, rfl => ⟨rfl, e⟩

public
theorem next?_eq {c q} : p.next? = some (c, q) →
    q.offset = p.offset + 1 ∧ FiniteStream.next? p.after = some (c, q.after) :=
  nextOf_eq

public
instance : FiniteStream (Pos origin) γ where
  next?
  toList p := toList p.after
  toList_eq p := (toList_eq p.after).trans $ p.map_next?.rec $ p.next?.rec rfl fun _ => rfl

end Pos

end FiniteStream
