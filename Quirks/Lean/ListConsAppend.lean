-- Unparenthesized: parses as `(0 :: xs) ++ [2]` and `(1 :: xs) ++ [2]`
inductive WrappedRaw : List Nat → Prop
  | zero xs : WrappedRaw (0 :: xs ++ [2])
  | one  xs : WrappedRaw (1 :: xs ++ [2])

-- Parenthesized: `List.cons`-headed (`simp`-normal form)
inductive Wrapped : List Nat → Prop
  | zero xs : Wrapped (0 :: (xs ++ [2]))
  | one  xs : Wrapped (1 :: (xs ++ [2]))

-- 1. The two index forms are definitionally equal (`List.append` recurses on its first arg):
example (xs : List Nat) : (0 :: xs) ++ [2] = 0 :: (xs ++ [2]) := rfl

-- 2. `rw` and `simp` match syntactically, not up to unfolding `++`:
theorem wrappedRaw_iff (xs : List Nat) : WrappedRaw (0 :: (xs ++ [2])) ↔ True := by
  fail_if_success
    set_option linter.unusedSimpArgs false in
    simp [WrappedRaw.zero]
    done
  exact {mp _ := trivial, mpr _ := WrappedRaw.zero xs}

example (xs : List Nat) : WrappedRaw (0 :: xs ++ [2]) := by
  fail_if_success
    rw [wrappedRaw_iff] -- fails: `(0 :: xs) ++ [2]` does not syntactically match `0 :: (xs ++ [2])`
  rw [List.cons_append] -- extra normalization step needed first
  rw [wrappedRaw_iff]
  trivial

-- With `Wrapped`, the constructor index is already in `simp`-normal form, so `rw` matches directly:
theorem wrapped_iff (xs : List Nat) : Wrapped (0 :: (xs ++ [2])) ↔ True := by
  simp [Wrapped.zero]

example (xs : List Nat) : Wrapped (0 :: (xs ++ [2])) := by
  rw [wrapped_iff]
  trivial

-- 3. Head-constructor inversion: `0 :: _` vs `1 :: _` is syntactically exposed at the top level:
example (rest : List Nat) (h : Wrapped (0 :: rest)) : ∃ xs, rest = xs ++ [2] := by
  cases h with
  | zero xs => exact ⟨xs, rfl⟩
  -- `Wrapped.one` is immediately ruled out since `0 ≠ 1`
