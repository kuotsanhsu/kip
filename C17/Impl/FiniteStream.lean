module

@[expose] public section

/-! # Finite streams

A `Std.Stream` whose contents are a finite list, and positions in it that count what was read. -/

namespace Option

variable {α β : Type _}

/-- Cases on `o`, with the equation `x = o` kept in each case: once `x` is known, the cases reduce
(`casesEq_none`, `casesEq_some`), where a `match h : x` would not. -/
@[inline] def casesEq : (o : Option α) → {x : Option α} → x = o → (x = none → β) →
    ((a : α) → x = some a → β) → β
  | none, _, h, n, _ => n h
  | some a, _, h, _, f => f a h

variable {x : Option α} {n : x = none → β} {f : (a : α) → x = some a → β}

theorem casesEq_none (h : x = none) : x.casesEq rfl n f = n h :=
  match x, h with | _, rfl => rfl

theorem casesEq_some {a : α} (h : x = some a) : x.casesEq rfl n f = f a h :=
  match x, h with | _, rfl => rfl

end Option

class FiniteStream.{u, v} (ρ : Type u) (γ : outParam (Type v)) extends Std.Stream ρ γ where
  toList : ρ → List γ
  toList_eq s : toList s = (next? s).elim [] fun p => p.1 :: toList p.2

instance {γ} : FiniteStream (List γ) γ where
  next? | [] => none | c :: cs => some (c, cs)
  toList := id
  toList_eq | [] | _ :: _ => rfl

namespace FiniteStream

export Std.Stream (next?)
variable {ρ γ} [FiniteStream ρ γ]

/-- What a step reads is the first element. -/
theorem toList_of_next? {s t : ρ} {c : γ} (h : next? s = some (c, t)) :
    toList s = c :: toList t :=
  (toList_eq s).trans <| Eq.subst
    (motive := fun o : Option (γ × ρ) => o.elim [] (fun p => p.1 :: toList p.2) = c :: toList t)
    h.symm rfl

/-- A step shortens the stream. -/
theorem length_lt {s t : ρ} {c : γ} (h : next? s = some (c, t)) :
    (toList t).length < (toList s).length :=
  Eq.subst (motive := fun l => (toList t).length < l.length) (toList_of_next? h).symm
    Nat.le.refl

theorem next?_eq_none {s : ρ} : next? s = none ↔ toList s = [] where
  mp h := (toList_eq s).trans
    (Eq.subst (motive := fun o : Option (γ × ρ) => o.elim [] (fun p => p.1 :: toList p.2) = [])
      h.symm rfl)
  mpr h := match next? s, (toList_eq s).symm.trans h with | none, _ => rfl

theorem next?_eq_some {s : ρ} {c : γ} {w} (h : toList s = c :: w) :
    ∃ t, next? s = some (c, t) ∧ toList t = w :=
  match next? s, (toList_eq s).symm.trans h with
  | some (_, t), h => match List.cons.inj h with | ⟨rfl, h⟩ => ⟨t, rfl, h⟩

-- Loops over a stream match on `next? s`, binding `(c, t)`: through `Option.elim` and projections,
-- the compiler would box the character and the stream in each step.

/-- The first `n` elements of `s`, read one at a time. -/
def read (s : ρ) : Nat → List γ
  | 0 => []
  | n + 1 => match next? s with | some (c, t) => c :: read t n | none => []

/-- Whether one of the first `n` elements of `s` satisfies `f`, read one at a time, nothing
built. -/
def any (s : ρ) (f : γ → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => match next? s with | some (c, t) => f c || any t f n | none => false

theorem any_eq (s : ρ) (f : γ → Bool) : ∀ n, any s f n = (read s n).any f
  | 0 => rfl
  | n + 1 => match (motive := ∀ o : Option (γ × ρ),
        (match o with | some (c, t) => f c || any t f n | none => false) =
          (match o with | some (c, t) => c :: read t n | none => []).any f) next? s with
    | some (c, t) => congrArg (f c || ·) (any_eq t f n)
    | none => rfl

/-- `s` after `n` steps, or at its end: where a lexer that read `n` elements stands. -/
def drop (s : ρ) : Nat → ρ
  | 0 => s
  | n + 1 => match next? s with | some (_, t) => drop t n | none => s

theorem drop_of_none {s : ρ} (h : next? s = none) : ∀ n, drop s n = s
  | 0 => rfl
  | n + 1 => match (motive := ∀ o : Option (γ × ρ), o = none →
        (match o with | some (_, t) => drop t n | none => s) = s) next? s, h with
    | none, _ => rfl

theorem drop_succ_of_next? {s t : ρ} {c : γ} (h : next? s = some (c, t)) (n : Nat) :
    drop s (n + 1) = drop t n :=
  match (motive := ∀ o : Option (γ × ρ), o = some (c, t) →
      (match o with | some (_, t) => drop t n | none => s) = drop t n) next? s, h with
  | _, rfl => rfl

theorem drop_add (s : ρ) : ∀ m n, drop s (m + n) = drop (drop s m) n
  | 0, n => congrArg (drop s) n.zero_add
  | m + 1, n => (congrArg (drop s) (m.add_right_comm 1 n)).trans <|
    match (motive := ∀ o : Option (γ × ρ), next? s = o →
        (match o with | some (_, t) => drop t (m + n) | none => s) =
          drop (match o with | some (_, t) => drop t m | none => s) n) next? s, rfl with
    | some (_, t), _ => drop_add t m n
    | none, h => (drop_of_none h n).symm

theorem drop_succ (s : ρ) (n : Nat) {c : γ} {t : ρ} (h : next? (drop s n) = some (c, t)) :
    drop s (n + 1) = t :=
  (drop_add s n 1).trans <|
    match (motive := ∀ o : Option (γ × ρ), o = some (c, t) →
        (match o with | some (_, t) => drop t 0 | none => drop s n) = t) next? (drop s n), h with
    | _, rfl => rfl

/-- The stream after `k` steps holds what is left of the list after `k`. -/
theorem toList_drop (s : ρ) : ∀ k, toList (drop s k) = (toList s).drop k
  | 0 => rfl
  | k + 1 => match (motive := ∀ o : Option (γ × ρ), next? s = o →
        toList (match o with | some (_, t) => drop t k | none => s) = (toList s).drop (k + 1))
      next? s, rfl with
    | some (_, t), h =>
      (toList_drop t k).trans (congrArg (List.drop (k + 1)) (toList_of_next? h)).symm
    | none, h =>
      Eq.subst (motive := fun l : List γ => l = l.drop (k + 1)) (next?_eq_none.mp h).symm rfl

theorem read_eq (s : ρ) : ∀ n, read s n = (toList s).take n
  | 0 => rfl
  | n + 1 => (match (motive := ∀ o : Option (γ × ρ),
        (match o with | some (c, t) => c :: read t n | none => []) =
          (o.elim [] fun p => p.1 :: toList p.2).take (n + 1)) next? s with
    | some (c, t) => congrArg (c :: ·) (read_eq t n)
    | none => rfl).trans (congrArg (List.take (n + 1)) (toList_eq s).symm)

recall String.Slice.Pos
/-- A position in the stream from `origin`: the stream after it, and the count of elements read to
get there. -/
structure Pos (origin : ρ) where
  after : ρ
  offset : Nat
  offset_le : offset ≤ (toList origin).length
  drop_offset : (toList origin).drop offset = toList after
  /-- The position is the one `offset` steps from `origin`: so a position is its offset. -/
  after_eq : after = drop origin offset

namespace Pos

def startPos (origin : ρ) : Pos origin := ⟨origin, 0, Nat.zero_le _, rfl, rfl⟩

variable {origin : ρ}

theorem offset_eq {p q : Pos origin} (e : p.offset = q.offset) : toList p.after = toList q.after :=
  p.drop_offset.symm.trans (e.symm.rec q.drop_offset)

/-- A position is its offset. -/
theorem ext : ∀ {p q : Pos origin}, p.offset = q.offset → p = q
  | ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, rfl => rfl

/-- One step from `p`, given what the stream after `p` steps to. -/
@[inline]
def nextOf (p : Pos origin) : (o : Option (γ × ρ)) → FiniteStream.next? p.after = o →
    Option (γ × Pos origin)
  | none, _ => none
  | some (c, s), h =>
    have e : (toList origin).drop p.offset = c :: toList s :=
      p.drop_offset.trans (toList_of_next? h)
    some ⟨c, s, p.offset + 1,
      Nat.lt_of_not_le fun hle => (nomatch e.symm.trans (List.drop_eq_nil_of_le hle)),
      List.drop_add_one_eq_tail_drop.trans (congrArg List.tail e),
      (drop_succ origin p.offset
        (Eq.subst (motive := (FiniteStream.next? · = _)) p.after_eq h)).symm⟩

@[inline]
def next? (p : Pos origin) : Option (γ × Pos origin) := p.nextOf (FiniteStream.next? p.after) rfl

theorem map_nextOf (p : Pos origin) :
    ∀ o h, (p.nextOf o h).map (Prod.map id after) = o
  | none, _ | some _, _ => rfl

theorem map_next? (p : Pos origin) : p.next?.map (Prod.map id after) = FiniteStream.next? p.after :=
  p.map_nextOf _ rfl

theorem nextOf_eq (p : Pos origin) {c : γ} {q : Pos origin} :
    ∀ o h, p.nextOf o h = some (c, q) →
      q.offset = p.offset + 1 ∧ FiniteStream.next? p.after = some (c, q.after)
  | some _, h, rfl => ⟨rfl, h⟩

theorem next?_eq (p : Pos origin) {c : γ} {q : Pos origin} (h : p.next? = some (c, q)) :
    q.offset = p.offset + 1 ∧ FiniteStream.next? p.after = some (c, q.after) :=
  p.nextOf_eq _ rfl h

instance : FiniteStream (Pos origin) γ where
  next?
  toList p := toList p.after
  toList_eq p := (toList_eq p.after).trans <| p.map_next?.rec <| p.next?.rec rfl fun _ => rfl

end Pos

end FiniteStream
