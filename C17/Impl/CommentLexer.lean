module

public import C17.Theory.Comment
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

@[expose] public section

/-! # Lexing comments (6.4.9) and white space

A block comment is read to the first `*/` (§6.4.9p1), a line comment to the next new-line
(§6.4.9p2), white space as far as it goes. Each lexer carries its proof of longest match against
the languages of `C17.Spec.Comment`. -/

/-- What a line comment holds: anything but a new-line. -/
def NotNewLine (c : Char) : Prop := c ≠ '\n'

instance : DecidablePred NotNewLine := fun _ => inferInstanceAs (Decidable (¬_))

instance : CharClass NotNewLine where
  ranges := [('\x00', '\t'), ('\x0B', CharSet.maxChar)]
  mem c h := by char_ranges c [NotNewLine]

namespace FiniteStream.Lexer

namespace blockComment

variable {ρ : Type} [FiniteStream ρ Char]

/-- Read up to the first `*/`, where `star` says whether the last character read was `*`. -/
@[specialize] def close (star : Bool) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => none
  | some (c, t) => if star && c == '/' then some (t, n + 1) else close (c == '*') t (n + 1)
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

theorem close_eq (star : Bool) (s : ρ) (n : Nat) :
    (close star s n).map (fun p => toList p.1) =
      BlockComment.afterClose ((if star then ['*'] else []) ++ toList s) :=
  close.induct_unfolding (motive := fun star s _ r => r.map (fun p : ρ × Nat => toList p.1) =
      BlockComment.afterClose ((if star then ['*'] else []) ++ toList s))
    (fun star _ _ h => Eq.subst (motive := fun l =>
        none = BlockComment.afterClose ((if star then ['*'] else []) ++ l))
      (next?_eq_none.mp h).symm (match star with | true | false => rfl))
    (fun star _ _ _ t h hc => Eq.subst (motive := fun l =>
        some (toList t) = BlockComment.afterClose ((if star then ['*'] else []) ++ l))
      (toList_of_next? h).symm (match star, Bool.and_eq_true_iff.mp hc with
        | _, ⟨rfl, hc⟩ => Eq.subst (motive := fun d =>
            some (toList t) = BlockComment.afterClose (['*'] ++ d :: toList t))
          (eq_of_beq hc).symm rfl))
    (fun star _ _ _ _ h hc ih => ih.trans (Eq.subst (motive := fun l =>
        _ = BlockComment.afterClose ((if star then ['*'] else []) ++ l))
      (toList_of_next? h).symm (BlockComment.afterClose_step hc).symm))
    star s n

theorem steps_close (star : Bool) (s : ρ) (n : Nat) {u m} :
    close star s n = some (u, m) → StepRel s n u m :=
  close.induct_unfolding (motive := fun _ s n r => ∀ {u m}, r = some (u, m) → StepRel s n u m)
    (fun _ _ _ _ => nofun)
    (fun _ s n _ _ h _ _ _ hr => Eq.subst (motive := fun q : ρ × Nat => StepRel s n q.1 q.2)
      (Option.some.inj hr) (StepRel.step h n))
    (fun _ _ n _ _ h _ ih _ _ hr => (StepRel.step h n).trans (ih hr))
    star s n

/-- The rest of a block comment, after its `/*`. -/
@[inline] def tail : Lexer BlockComment.Tail where
  runN := close false
  munch s n := Eq.subst (motive := MaxMunch _ _) (close_eq false s n).symm
    (BlockComment.munch_afterClose_tail (toList s))
  steps := steps_close false
  nullable := false
  first := CharSet.univ
  follow := []
  nullable_ok | ⟨_, e, _⟩ => nomatch (List.append_eq_nil_iff.mp e.symm).2
  first_ok _ := CharSet.mem_univ _
  follow_ok _ _ _ h h' := (BlockComment.Tail.stop h h').elim

end blockComment

/-- A block comment: `/`, `*`, then the rest. -/
@[inline] def blockComment : Lexer BlockComment :=
  ((eq '/').seq ((eq '*').seq blockComment.tail)).subst fun w => (BlockComment.iff_tail w).symm

/-- A line comment. -/
@[inline] def lineComment : Lexer LineComment :=
  ((eq '/').seq ((eq '/').seq (star NotNewLine))).subst fun w =>
    { mp h := match w, h with
        | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩ => ⟨s, rfl, hs⟩
      mpr h := match w, h with
        | _, ⟨s, rfl, hs⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩ }

/-- White space, as much as there is. -/
@[inline] def whiteSpaces : Lexer WhiteSpaces := star WhiteSpace

end FiniteStream.Lexer
