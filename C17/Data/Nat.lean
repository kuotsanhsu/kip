module

@[expose] public section

namespace Nat

/-- An index moved `k > 0` on is nearer the bound `n`: the measure of a loop over indices. -/
theorem sub_lt_of_eq_add {n i k : Nat} (h : i < n) (hk : 0 < k) : ∀ {j}, j = i + k → n - j < n - i
  | _, rfl => Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right hk)

end Nat
