module

public import C17.Impl.FiniteStream
public import C17.Spec.Splice
import C17.Theory.Phases

/-! # The splice stream: see `C17.Spec.Splice` -/

namespace FiniteStream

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

end FiniteStream
