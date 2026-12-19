module

@[expose] public section

namespace Prod

abbrev map₂ {α β₁ β₂} (g : β₁ → β₂) : α × β₁ → α × β₂ := map id g

end Prod
