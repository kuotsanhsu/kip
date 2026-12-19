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
def casesEq : (o : Option α) → {x : Option α} → x = o → (x = none → β) → ((a : α) → x = some a → β) → β
  | none, _, h, n, _ => n h
  | some a, _, h, _, f => f a h

variable {x : Option α} {n : x = none → β} {f : (a : α) → x = some a → β}

public
theorem casesEq_none (h : x = none) : x.casesEq rfl n f = n h :=
  match x, h with | _, rfl => rfl

public
theorem casesEq_some {a} (h : x = some a) : x.casesEq rfl n f = f a h :=
  match x, h with | _, rfl => rfl

end Option
