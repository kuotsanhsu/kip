module

@[expose] public section

namespace List

variable {α}

def All (p : α → Prop) (as : List α) : Prop := ∀ a ∈ as, p a

end List
