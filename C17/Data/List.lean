module

@[expose] public section

namespace List

/-- The first element of a list is the first of any list it starts. -/
theorem mem_head?_append {γ} {s t : List γ} {c : γ} (h : c ∈ s.head?) : c ∈ (s ++ t).head? :=
  head?_append.trans (congrArg (·.or t.head?) h)

end List
