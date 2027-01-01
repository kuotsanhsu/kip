module

public import C17.Spec.IntegerConstant
public import C17.Spec.PreprocessingToken

/-! # Decidability of the specification

Each character class of `C17.Spec` decided, as directly as its definition allows: what the lexers
test and the proofs decide. -/

variable {c}

public
theorem WhiteSpace.iff :
    WhiteSpace c ↔ c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\x0B' ∨ c = '\x0C' where
  mp | space | horizontalTab | newLine | verticalTab | formFeed => by simp
  mpr h := match c, h with
    | _, .inl rfl => space
    | _, .inr $ .inl rfl => horizontalTab
    | _, .inr $ .inr $ .inl rfl => newLine
    | _, .inr $ .inr $ .inr $ .inl rfl => verticalTab
    | _, .inr $ .inr $ .inr $ .inr rfl => formFeed

public
theorem HexadecimalDigit.iff :
    HexadecimalDigit c ↔ Digit c ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F') where
  mp | digit h => .inl h | lower h => .inr $ .inl h | upper h => .inr $ .inr h
  mpr | .inl h => digit h | .inr $ .inl h => lower h | .inr $ .inr h => upper h

public
instance : DecidablePred WhiteSpace := fun _ => decidable_of_iff _ WhiteSpace.iff.symm
@[inline]
public
instance : DecidablePred Digit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred OctalDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred HexadecimalDigit := fun _ => decidable_of_iff _ HexadecimalDigit.iff.symm

@[inline]
public
instance : DecidablePred Nondigit := fun _ => inferInstanceAs (Decidable (_ ∨ _))

public
instance : DecidablePred Sign := fun _ => inferInstanceAs (Decidable (_ ∨ _))
public
instance : DecidablePred HChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred QChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))

public
instance : DecidablePred NonzeroDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred IsX := fun _ => inferInstanceAs (Decidable (_ ∨ _))
public
instance : DecidablePred UnsignedSuffix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
