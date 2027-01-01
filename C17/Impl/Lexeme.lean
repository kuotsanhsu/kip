module

public import C17.Impl.FiniteStream
public import C17.Spec.MaxMunch
import C17.Theory.MaxMunch

/-! # Lexemes, and what a run reads

What every lexer returns, whether built from combinators (`C17.Impl.Lexer`) or run by an automaton
(`C17.Impl.Automaton`). -/

namespace FiniteStream

variable {ρ γ} [FiniteStream ρ γ]

/-- The lexeme of `L` at `origin`: the longest prefix in `L`, given by the position just past it. -/
public
structure Lexeme (L : List γ → Prop) (origin : ρ) extends Pos origin where
  longest : MaxMunch L (toList origin) (some (toList after))

namespace Lexeme

variable {L : List γ → Prop} {origin : ρ}

/-- The characters of the lexeme: its spelling. -/
public
abbrev text (t : Lexeme L origin) : List γ := (toList origin).take t.offset

/-- The lexeme, then what follows it: all of `origin`. -/
public
theorem text_append (t : Lexeme L origin) : t.text ++ toList t.after = toList origin :=
  (congrArg (t.text ++ ·) t.drop_offset.symm).trans (List.take_append_drop ..)

public
theorem take_offset (t : Lexeme L origin) : L t.text :=
  let ⟨_, hp, e⟩ := t.longest.sound_some
  List.append_cancel_right (e.symm.trans t.text_append.symm) ▸ hp

public
theorem le_offset (t : Lexeme L origin) {k : Nat} (hk : k ≤ (toList origin).length)
    (h : L ((toList origin).take k)) : k ≤ t.offset :=
  Nat.le_of_sub_le_sub_left hk $
    calc (toList origin).length - t.offset
     _ = (toList t.after).length := t.length_after.symm
     _ ≤ ((toList origin).drop k).length := (t.longest.max_some h (List.take_append_drop ..).symm).length_le
     _ = (toList origin).length - k := List.length_drop

/-- The characters of the lexeme, read from `origin` again. -/
@[inline]
public
def read (t : Lexeme L origin) : List γ := FiniteStream.read origin t.offset
public
theorem read_eq (t : Lexeme L origin) : t.read = t.text := FiniteStream.read_eq origin t.offset

/-- Whether a character of the lexeme satisfies `f`, read from `origin` again, nothing built. -/
@[inline]
public
def any (t : Lexeme L origin) (f : γ → Bool) : Bool :=
  FiniteStream.any origin f t.offset
public
theorem any_eq (t : Lexeme L origin) (f : γ → Bool) : t.any f = t.text.any f :=
  (FiniteStream.any_eq origin f t.offset).trans (congrArg (List.any · f) (FiniteStream.read_eq ..))

/-- Lexemes are unique: `L` and `origin` determine the offset. -/
theorem offset_eq (t u : Lexeme L origin) : t.offset = u.offset :=
  Nat.le_antisymm (u.le_offset t.offset_le t.take_offset) (t.le_offset u.offset_le u.take_offset)

/-- **Lexemes are unique**: `L` and `origin` determine the lexeme, position and all, so any code
that finds one finds the same as any other (`Pos.ext`). -/
public
instance : Subsingleton (Lexeme L origin) where
  allEq t u := match t, u, Pos.ext (offset_eq t u) with
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

end Lexeme

/-- The lexeme of `L` at `origin` ends at `after`, `n` characters on: a `Lexeme` that is not built. -/
public
inductive IsLexeme (L : List γ → Prop) (origin : ρ) : ρ → Nat → Prop where
  | mk (t : Lexeme L origin) : IsLexeme L origin t.after t.offset

/-- What a run of a lexer did, from `s` with count `n` to `t` with count `m`: it read `m - n`
characters, and `t` is `s` after them. -/
public
structure StepRel (s : ρ) (m : Nat) (t : ρ) (n : Nat) : Prop where
  le : m ≤ n
  sub_le : n - m ≤ (toList s).length
  eq : drop s (n - m) = t

namespace StepRel

variable {s t : ρ} {m n : Nat}

public
theorem drop_eq (h : StepRel s m t n) : (toList s).drop (n - m) = toList t :=
  h.eq.rec (toList_drop s (n - m)).symm

public
theorem refl : StepRel s m s m where
  le := m.le_refl
  sub_le := trans m.sub_self (Nat.zero_le _)
  eq := congrArg (drop s) m.sub_self

public
theorem step {c} (h : next? s = some (c, t)) (n : Nat) : StepRel s n t (n + 1) where
  le := n.le_succ
  sub_le := by simp [toList_of_next? h]
  eq := congrArg (drop s) (n.add_sub_cancel_left 1) |>.trans (drop_succ h)

variable {s st t : ρ} {m mn n : Nat}

public
theorem trans (hs : StepRel s m st mn) (ht : StepRel st mn t n) : StepRel s m t n :=
  let x := mn - m
  let y := n - mn
  {
    le := Nat.le_trans hs.le ht.le
    sub_le :=
      have := hs.sub_le
      have := ht.sub_le
      have :=
        calc (toList st).length
         _ = ((toList s).drop x).length := congrArg List.length hs.drop_eq.symm
         _ = (toList s).length - x := List.length_drop
      by omega
    eq :=
      calc drop s (n - m)
       _ = drop s (x + y) := congrArg (drop s) $ have := hs.le; have := ht.le; by omega
       _ = drop (drop s x) y := drop_add s x y
       _ = drop st y := congrArg (drop · y) hs.eq
       _ = t := ht.eq
  }

/-- Of two runs from the same place, the one that read more has the shorter rest. -/
public
theorem suffix_of_le (hs : StepRel st mn s m) (ht : StepRel st mn t n) (h : m ≥ n) : toList s <:+ toList t :=
  let k := m - n
  let l := toList st
  calc toList s
   _ = l.drop (m - mn) := hs.drop_eq.symm
   _ = l.drop (n - mn + k) := congrArg l.drop $ have := ht.le; by omega
   _ = (l.drop (n - mn)).drop k := l.drop_drop.symm
   _ = (toList t).drop k := congrArg (List.drop k) ht.drop_eq
   _ <:+ toList t := (toList t).drop_suffix k

end StepRel

/-- `o` is the run of `L` at `s`: its longest match, and the count of what it read. -/
public
structure Run (L : List γ → Prop) (s : ρ) (n : Nat) (o : Option (ρ × Nat)) : Prop where
  munch : MaxMunch L (toList s) (o.map (toList ∘ Prod.fst))
  steps {t m} : o = some (t, m) → StepRel s n t m

end FiniteStream
