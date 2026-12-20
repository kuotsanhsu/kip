module

namespace Nat

variable {a b c : Nat}

public
theorem sub_lt_of_eq_add (h : a > b) (hc : c > 0) : ∀ {d}, d = b + c → a - d < a - b
  | _, rfl => Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right hc)

end Nat
