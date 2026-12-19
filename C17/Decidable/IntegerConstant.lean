module

public import C17.Spec.IntegerConstant
import C17.Decidable.Characters

public
instance : DecidablePred NonzeroDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
public
instance : DecidablePred IsX := fun _ => inferInstanceAs (Decidable (_ ∨ _))
public
instance : DecidablePred UnsignedSuffix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
public
instance : DecidablePred LongSuffix := fun _ => inferInstanceAs (Decidable (_ ∨ _))
