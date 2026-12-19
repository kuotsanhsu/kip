module

namespace Prod

public
abbrev map₂ {α β₁ β₂} (g : β₁ → β₂) : α × β₁ → α × β₂ := map id g

end Prod
