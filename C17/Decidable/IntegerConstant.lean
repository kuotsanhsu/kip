module

public import C17.Spec.IntegerConstant
public import C17.Decidable.Characters

@[expose] public section

instance : DecidablePred NonzeroDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsX := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred UnsignedSuffix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred LongSuffix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
