module

@[expose] public section

/-! # Finite streams

A `Std.Stream` whose contents are a finite list, and positions in it that count what was read. -/

class FiniteStream.{u, v} (ρ : Type u) (γ : outParam (Type v)) extends Std.Stream ρ γ where
  toList : ρ → List γ
  toList_eq s : toList s = (next? s).rec [] fun (c, s) => c :: toList s

instance {γ} : FiniteStream (List γ) γ where
  next? | [] => none | c :: cs => some (c, cs)
  toList := id
  toList_eq | [] | _ :: _ => rfl

namespace FiniteStream

export Std.Stream (next?)
variable {ρ γ} [FiniteStream ρ γ]

/-- A step shortens the stream. -/
theorem length_lt {s t : ρ} {c : γ} (h : next? s = some (c, t)) :
    (toList t).length < (toList s).length :=
  Eq.subst (motive := fun l => (toList t).length < l.length)
    ((toList_eq s).trans (h.symm.rec
      (motive := fun o _ => o.rec [] (fun (c, s) => c :: toList s) = c :: toList t) rfl)).symm
    Nat.le.refl

theorem next?_eq_none {s : ρ} : next? s = none ↔ toList s = [] where
  mp h := (toList_eq s).trans (h.symm.rec rfl)
  mpr h := match next? s, (toList_eq s).symm.trans h with | none, _ => rfl

theorem next?_eq_some {s : ρ} {c : γ} {w} (h : toList s = c :: w) :
    ∃ t, next? s = some (c, t) ∧ toList t = w :=
  match next? s, (toList_eq s).symm.trans h with
  | some (_, t), h => match List.cons.inj h with | ⟨rfl, h⟩ => ⟨t, rfl, h⟩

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
  | n + 1 => by unfold any read; split <;> simp [any_eq]

/-- `s` after `n` steps, or at its end: where a lexer that read `n` elements stands. -/
def drop (s : ρ) : Nat → ρ
  | 0 => s
  | n + 1 => match next? s with | some (_, t) => drop t n | none => s

theorem drop_succ (s : ρ) :
    ∀ n {c : γ} {t : ρ}, next? (drop s n) = some (c, t) → drop s (n + 1) = t
  | 0, _, _, h => by simp only [drop] at h ⊢; rw [h]
  | n + 1, _, _, h => by
    unfold drop at h ⊢; split at h; exact drop_succ _ n h; next e => exact nomatch e.symm.trans h

theorem drop_of_none {s : ρ} (h : next? s = none) : ∀ n, drop s n = s
  | 0 => rfl
  | _ + 1 => by rw [drop, h]

theorem drop_add (s : ρ) : ∀ m n, drop s (m + n) = drop (drop s m) n
  | 0, _ => by rw [Nat.zero_add]; rfl
  | m + 1, n => by
    rw [Nat.add_right_comm, drop, drop]; split; exact drop_add _ m n
    exact (drop_of_none ‹_› n).symm

theorem read_eq (s : ρ) : ∀ n, read s n = (toList s).take n
  | 0 => rfl
  | n + 1 => by
    rw [read, toList_eq s]; cases next? s with | none => rfl | some p => simp [read_eq]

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
theorem ext {p q : Pos origin} (e : p.offset = q.offset) : p = q := by
  obtain ⟨_, _, _, _, ha⟩ := p; obtain ⟨_, _, _, _, hb⟩ := q; cases e; cases ha.trans hb.symm; rfl

@[inline]
def next? : Pos origin → Option (γ × Pos origin)
  | {after, offset, drop_offset, after_eq, ..} => match h : FiniteStream.next? after with
    | none => none
    | some (c, s) => some ⟨c, s, offset + 1, ?h, ?e, (drop_succ origin offset
        (Eq.subst (motive := (FiniteStream.next? · = _)) after_eq h)).symm⟩
where finally
  all_goals have := drop_offset.trans <| (toList_eq after).trans (h.symm.rec rfl)
  case h => exact Nat.lt_of_not_le fun hle => nomatch this.symm.trans (List.drop_eq_nil_of_le hle)
  case e => exact List.drop_add_one_eq_tail_drop.trans (congrArg List.tail this)

theorem map_next? :
    (p : Pos origin) → p.next?.map (Prod.map id after) = FiniteStream.next? p.after
  | ⟨_, _, _, _, _⟩ => by dsimp only [next?]; split <;> exact Eq.symm ‹_›

theorem next?_eq {c : γ} {q : Pos origin} : (p : Pos origin) → p.next? = some (c, q) →
    q.offset = p.offset + 1 ∧ FiniteStream.next? p.after = some (c, q.after)
  | ⟨_, _, _, _, _⟩, h => by
    dsimp only [next?] at h; split at h; cases h; cases h; exact ⟨rfl, ‹_›⟩

instance : FiniteStream (Pos origin) γ where
  next?
  toList p := toList p.after
  toList_eq p := (toList_eq p.after).trans <| p.map_next?.rec <| p.next?.rec rfl fun _ => rfl

end Pos

end FiniteStream
