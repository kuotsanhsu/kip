module

public import C17.Impl.Lexer
public import C17.Decidable
public import C17.Spec.Comment
import C17.Impl.CharactersLexer
import C17.Theory.Comment
public import C17.Data.Char

/-! # Lexing comments (6.4.9) and white space

A block comment is read to the first `*/` (§6.4.9p1), a line comment to the next new-line
(§6.4.9p2), white space as far as it goes. Each lexer carries its proof of longest match against
the languages of `C17.Spec.Comment`. -/

/-- What a line comment holds: anything but a new-line. -/
@[expose]
public
def NotNewLine (c : Char) : Prop := c ≠ '\n'

public
instance : DecidablePred NotNewLine := fun _ => inferInstanceAs (Decidable (¬_))

public
instance : CharClass NotNewLine where
  ranges := [('\x00', '\t'), ('\x0B', Char.maxValue)]
  mem c h := by char_ranges c [NotNewLine]

namespace FiniteStream.Lexer

namespace blockComment

variable {ρ : Type} [FiniteStream ρ Char]

/-- Read up to the first `*/`, where `star` says whether the last character read was `*`. -/
@[specialize]
def close (star : Bool) (s : ρ) (n : Nat) : Option (ρ × Nat) :=
  match _h : next? s with
  | none => none
  | some (c, t) => if star && c == '/' then some (t, n + 1) else close (c == '*') t (n + 1)
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

theorem close_eq : ∀ (star : Bool) (s : ρ) (n : Nat),
    BlockComment.afterClose ((if star then ['*'] else []) ++ toList s) =
      (close star s n).map (toList ∘ Prod.fst) :=
  let pre (star : Bool) l := BlockComment.afterClose ((if star then ['*'] else []) ++ l)
  close.induct_unfolding (motive := fun star s _ r => pre star (toList s) = r.map (toList ∘ Prod.fst))
    (fun star _ _ h => (congrArg (pre star) (next?_eq_none.mp h)).trans $
      match star with | true | false => rfl)
    (fun star _ _ _ t h hc => (congrArg (pre star) (toList_of_next? h)).trans $
      match star, Bool.and_eq_true_iff.mp hc with
      | _, ⟨rfl, hc⟩ => congrArg (fun d => BlockComment.afterClose ('*' :: d :: toList t)) (eq_of_beq hc))
    (fun star s _ c t h hc ih =>
      calc pre star (toList s)
       _ = pre star (c :: toList t) := congrArg (pre star) (toList_of_next? h)
       _ = pre (c == '*') (toList t) := BlockComment.afterClose_step hc
       _ = _ := ih)

theorem steps_close : ∀ (star : Bool) (s : ρ) (n : Nat) {u m},
    close star s n = some (u, m) → StepRel s n u m :=
  close.induct_unfolding (motive := fun _ s n r => ∀ {u m}, r = some (u, m) → StepRel s n u m)
    (fun _ _ _ _ => nofun)
    (fun _ s n _ _ h _ _ _ hr => (Option.some.inj hr).subst (motive := (StepRel s n).uncurry) (StepRel.step h n))
    (fun _ _ n _ _ h _ ih _ _ hr => (StepRel.step h n).trans (ih hr))

/-- The rest of a block comment, after its `/*`. -/
@[inline]
def tail : Lexer BlockComment.Tail where
  runN := close false
  munch s n := (close_eq false s n).subst (motive := MaxMunch _ _)
    (BlockComment.munch_afterClose_tail (toList s))
  steps := steps_close false
  nullable := false
  first := CharSet.univ
  follow := []
  nullable_ok | ⟨_, e, _⟩ => nomatch (List.append_eq_nil_iff.mp e.symm).right
  first_ok _ := CharSet.mem_univ _
  follow_ok _ _ _ h h' := (BlockComment.Tail.stop h h').elim

end blockComment

/-- A block comment: `/`, `*`, then the rest. -/
@[inline]
public
def blockComment : Lexer BlockComment :=
  ((eq '/').seq ((eq '*').seq blockComment.tail)).subst fun w => (BlockComment.iff_tail w).symm

/-- A line comment. -/
@[inline]
public
def lineComment : Lexer LineComment :=
  ((eq '/').seq ((eqAgain '/').seq (star NotNewLine))).subst fun w =>
    { mp h := match w, h with
        | _, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩ => ⟨s, rfl, hs⟩
      mpr h := match w, h with
        | _, ⟨s, rfl, hs⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, s, ⟨_, rfl, rfl⟩, hs, rfl⟩, rfl⟩ }

/-- White space, as much as there is. -/
@[inline]
public
def whiteSpaces : Lexer WhiteSpaces := star WhiteSpace

end FiniteStream.Lexer
