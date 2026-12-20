module

namespace Option

public
abbrev cases.{v, u} {α : Type u} {motive : Option α → Sort v} (none : motive none)
  (some : ∀ a, motive (some a)) (t : Option α) : motive t := casesOn t none some

variable {α : Type _} {β : Sort _}

/-- Cases on `o`, with the equation `x = o` kept in each case: once `x` is known, the cases reduce
(`casesEq_none`, `casesEq_some`), where a `match h : x` would not. -/
@[inline]
public
def casesEq : (o : Option α) → (o = none → β) → (∀ a, o = some a → β) → β
  | none, n, _ => n rfl
  | some a, _, f => f a rfl

variable {o : Option α} {f : o = none → β} {g : ∀ a, o = some a → β}

public
theorem casesEq_none (h : o = none) : o.casesEq f g = f h :=
  match o, h with | _, rfl => rfl

public
theorem casesEq_some {a} (h : o = some a) : o.casesEq f g = g a h :=
  match o, h with | _, rfl => rfl

end Option
