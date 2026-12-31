module

public import C17.Impl.FiniteStream

/-! # Finite iterators as finite streams, such as `String.chars` -/

namespace Std.Iter

variable {α γ} [Iterator α Id γ]

/-- One step of the iterator, unrolled so that it inlines into callers: a `yield` (the common
case) then costs no call and no allocation. Only a `skip` reaches the out-of-line `loop`. -/
@[expose, inline]
public
def next? [Iterators.Finite α Id] (it : @Iter α γ) : Option (γ × @Iter α γ) :=
  match it.step with
  | .yield it c _ => some (c, it)
  | .skip it _ => go it
  | .done _ => none
where
  go [Iterators.Finite α Id] (it : @Iter α γ) : Option (γ × @Iter α γ) :=
    match it.step with
    | .yield it c _ => some (c, it)
    | .skip it _ => go it
    | .done _ => none
  termination_by it.finitelyManySteps

public
theorem toList_eq_loop [Iterators.Finite α Id] :
    ∀ it : @Iter α γ, it.toList = (next?.go it).elim [] fun p => p.fst :: p.snd.toList :=
  next?.go.induct_unfolding (fun it r => it.toList = r.elim [] fun p => p.fst :: p.snd.toList)
    (fun it _ _ _ e => it.toList_eq_match_step.trans (e.symm.rec rfl))
    (fun it _ _ e ih => it.toList_eq_match_step.trans (e.symm.rec ih))
    (fun it _ e => it.toList_eq_match_step.trans (e.symm.rec rfl))

public
instance [Iterators.Finite α Id] : FiniteStream (@Iter α γ) γ where
  next?
  toList
  toList_eq it := next?.fun_cases_unfolding it
    (fun r => it.toList = r.elim [] fun p => p.fst :: p.snd.toList)
    (fun _ _ _ e => it.toList_eq_match_step.trans (e.symm.rec rfl))
    (fun it' _ e => it.toList_eq_match_step.trans (e.symm.rec (toList_eq_loop it')))
    (fun _ e => it.toList_eq_match_step.trans (e.symm.rec rfl))

end Std.Iter
