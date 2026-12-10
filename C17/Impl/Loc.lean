module

public import C17.Impl.FiniteStream

@[expose] public section

/-! # Locations: positions that count lines

A location in a stream of characters is a position together with the number of new-line characters
before it, its line, counted from 0. Locations are themselves a stream, so a lexer run over
locations keeps count of lines as it reads, and every token it returns says where it starts and
ends: offset and line.

**DD 6.10.4p2** `Behavior.lineCounter`: the count is of the new-lines in this stream. A line number
in the sense of 6.10.4p2 is one more than the new-lines read or introduced in translation phase 1,
so over the output of phase 2, the new-lines that line splicing deleted are not counted.

**DD 5.1.1.2p1, phase 3** `Behavior.commentNewLines`: new-lines within a block comment are
counted, although phase 3 replaces the comment by one space. -/

namespace FiniteStream

universe u
variable {ρ : Type u} [FiniteStream ρ Char] {origin : ρ}

/-- A position in `origin`, with the number of new-line characters before it. -/
structure Loc (origin : ρ) extends Pos origin where
  line : Nat
  line_eq : line = ((toList origin).take offset).count '\n'

namespace Loc

/-- The start, on line 0. -/
def startLoc (origin : ρ) : Loc origin := ⟨.startPos origin, 0, rfl⟩

theorem line_step (p : Loc origin) {c q} (h : p.toPos.next? = some (c, q)) :
    (if c = '\n' then p.line + 1 else p.line) = ((toList origin).take q.offset).count '\n' := by
  obtain ⟨e₁, e₂⟩ := Pos.next?_eq p.toPos h
  have : (toList origin)[p.offset]? = some c := by
    rw [← List.head?_drop, p.drop_offset, toList_eq p.after, e₂]; rfl
  rw [e₁, List.take_add_one, this, Option.toList_some, List.count_append, List.count_singleton,
    ← p.line_eq]
  split <;> simp_all

@[inline] def next? (p : Loc origin) : Option (Char × Loc origin) :=
  match h : p.toPos.next? with
  | none => none
  | some (c, q) => some (c, ⟨q, if c = '\n' then p.line + 1 else p.line, p.line_step h⟩)

theorem map_next? (p : Loc origin) : p.next?.map (Prod.map id toPos) = p.toPos.next? :=
  next?.fun_cases_unfolding p (fun r => r.map (Prod.map id toPos) = p.toPos.next?)
    (fun h => h.symm) (fun _ _ h => h.symm)

instance : FiniteStream (Loc origin) Char where
  next?
  toList p := toList p.after
  toList_eq p := by
    show toList p.toPos = _
    rw [toList_eq p.toPos, show Std.Stream.next? p.toPos = p.toPos.next? from rfl, ← p.map_next?]
    cases p.next? <;> rfl

end Loc

end FiniteStream
