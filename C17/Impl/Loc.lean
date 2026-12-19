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
    (if c = '\n' then p.line + 1 else p.line) = ((toList origin).take q.offset).count '\n' :=
  match p.toPos.next?_eq h with
  | ⟨e₁, e₂⟩ =>
    have hc : (toList origin)[p.offset]? = some c :=
      List.head?_drop.symm.trans (congrArg List.head? (p.drop_offset.trans (toList_of_next? e₂)))
    have e : ((toList origin).take q.offset).count '\n' =
        p.line + ([c].count '\n') :=
      (congrArg (fun n => ((toList origin).take n).count '\n') e₁).trans <|
        (congrArg (List.count '\n') List.take_add_one).trans <|
          (List.count_append ..).trans (congr (congrArg (· + ·) p.line_eq.symm)
            (congrArg (fun o => (o.toList).count '\n') hc))
    e.symm.subst $ by by_cases h : c = '\n' <;> simp [h]

@[inline]
def next? (p : Loc origin) : Option (Char × Loc origin) :=
  match h : p.toPos.next? with
  | none => none
  | some (c, q) => some ⟨c, q, if c = '\n' then p.line + 1 else p.line, p.line_step h⟩

theorem map_next? (p : Loc origin) : p.next?.map (Prod.map₂ toPos) = p.toPos.next? :=
  next?.fun_cases_unfolding p (fun r => r.map (Prod.map₂ toPos) = p.toPos.next?)
    Eq.symm (fun _ _ => Eq.symm)

instance : FiniteStream (Loc origin) Char where
  next?
  toList p := toList p.after
  toList_eq p :=
    (toList_eq p.toPos).trans $
    (congrArg (Option.elim · [] fun q => q.1 :: toList q.2.after) p.map_next?.symm).trans $
    (p.next?.casesOn (motive := fun o =>
      (o.map (Prod.map₂ toPos)).elim [] (fun q => q.1 :: toList q.2.after) =
        o.elim [] fun q => q.1 :: toList q.2.after) rfl fun _ => rfl)

end Loc

end FiniteStream
