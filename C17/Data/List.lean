module

namespace List

public
theorem mem_head?_append {γ} {c : γ} {s t : List γ} : c ∈ s.head? → c ∈ (s ++ t).head? :=
  head?_append.trans ∘ congrArg (flip Option.or t.head?)

end List
