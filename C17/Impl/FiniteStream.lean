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

theorem length_lt {s t : ρ} {c : γ} (h : next? s = some (c, t)) : (toList t).length < (toList s).length :=
  calc (toList t).length
   _ < (c :: toList t).length := Nat.le.refl
   _ = (toList s).length := by rw [toList_eq s, h]

/-- Take steps while `step` succeeds; each step must shorten the stream. -/
@[specialize]
def iterate (step : ρ → Option ρ) (h : ∀ s t, step s = some t → (toList t).length < (toList s).length)
    (s : ρ) : ρ :=
  match _e : step s with
  | some t => iterate step h t
  | none => s
termination_by (toList s).length
decreasing_by exact h s t _e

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
  | n + 1 => match next? s with
    | some (c, t) => c :: read t n
    | none => []

/-- Whether one of the first `n` elements of `s` satisfies `f`, read one at a time, nothing built. -/
def any (s : ρ) (f : γ → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => match next? s with
    | some (c, t) => f c || any t f n
    | none => false

theorem any_eq (s : ρ) (f : γ → Bool) (n : Nat) : any s f n = (read s n).any f := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold any read
    split <;> simp_all

/-- `s` after `n` steps, or at its end: where a lexer that read `n` elements stands. -/
def drop (s : ρ) : Nat → ρ
  | 0 => s
  | n + 1 => match next? s with
    | some (_, t) => drop t n
    | none => s

theorem drop_succ (s : ρ) (n : Nat) {c : γ} {t : ρ} (h : next? (drop s n) = some (c, t)) :
    drop s (n + 1) = t := by
  induction n generalizing s with
  | zero => simp only [drop] at h ⊢; rw [h]
  | succ n ih =>
    unfold drop at h ⊢
    split at h
    · next t' _ => exact ih t' h
    · next e => rw [e] at h; cases h

theorem drop_of_none {s : ρ} (h : next? s = none) : ∀ n, drop s n = s
  | 0 => rfl
  | _ + 1 => by rw [drop, h]

theorem drop_add (s : ρ) (m n : Nat) : drop s (m + n) = drop (drop s m) n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.add_right_comm, drop, drop]
    split
    · exact ih _
    · exact (drop_of_none ‹_› n).symm

theorem read_eq (s : ρ) (n : Nat) : read s n = (toList s).take n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [read, toList_eq s]
    cases next? s with
    | none => rfl
    | some p => obtain ⟨c, t⟩ := p; simp [ih]

recall String.Slice.Pos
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
  obtain ⟨a, n, _, _, ha⟩ := p; obtain ⟨b, m, _, _, hb⟩ := q
  cases e; cases ha.trans hb.symm; rfl

/-- Of two positions, the one further on has the shorter rest. -/
theorem suffix_of_le {p q : Pos origin} (h : q.offset ≤ p.offset) : toList p.after <:+ toList q.after :=
  p.drop_offset ▸ q.drop_offset ▸ Nat.add_sub_of_le h ▸ List.drop_drop ▸ List.drop_suffix ..

@[inline]
def next? : Pos origin → Option (γ × Pos origin)
  | {after, offset, drop_offset, after_eq, ..} => match h : FiniteStream.next? after with
    | none => none
    | some (c, s) => some ⟨c, s, offset + 1, ?h, ?e, (drop_succ origin offset (after_eq ▸ h)).symm⟩
where finally
  all_goals have := drop_offset.trans <| (toList_eq after).trans (h.symm.rec rfl)
  case h => exact Nat.lt_of_not_le fun hle => nomatch this.symm.trans (List.drop_eq_nil_of_le hle)
  case e => exact List.drop_add_one_eq_tail_drop.trans (congrArg List.tail this)

theorem map_next? (p : Pos origin) : p.next?.map (Prod.map id after) = FiniteStream.next? p.after := by
  obtain ⟨after, offset, _, _, _⟩ := p
  dsimp only [next?]
  split <;> rename_i h <;> exact h.symm

theorem next?_eq {c : γ} {q : Pos origin} (p : Pos origin) (h : p.next? = some (c, q)) :
    q.offset = p.offset + 1 ∧ FiniteStream.next? p.after = some (c, q.after) := by
  obtain ⟨after, offset, _, _, _⟩ := p
  dsimp only [next?] at h
  split at h
  · cases h
  · rename_i e; cases h; exact ⟨rfl, e⟩

instance : FiniteStream (Pos origin) γ where
  next?
  toList p := toList p.after
  toList_eq p := (toList_eq p.after).trans <| p.map_next?.rec <| p.next?.rec rfl fun _ => rfl

/-- Of two optional positions, the one further on, or the first on a tie. -/
@[inline] def longer : Option (Pos origin) → Option (Pos origin) → Option (Pos origin)
  | some p, some q => some (if q.offset ≤ p.offset then p else q)
  | some p, none => some p
  | none, q => q

end Pos

end FiniteStream
