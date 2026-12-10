import C17.Decidable.Characters

/-! # The character classes agree with core Lean's -/

example c : decide (Digit c) = c.isDigit := rfl
example c : decide (OctalDigit c) = ('0' <= c && c <= '7') := rfl
example c : decide (HexadecimalDigit c) = c.isHexDigit := (Bool.or_assoc ..).symm
