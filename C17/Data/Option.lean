module

namespace Option

public
abbrev cases.{v, u} {α : Type u} {motive : Option α → Sort v} (none : motive none)
  (some : ∀ a, motive (some a)) (t : Option α) : motive t := casesOn t none some

end Option
