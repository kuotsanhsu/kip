module

public import C17.Spec.PreprocessingToken
public import C17.Decidable.Characters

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
instance : DecidablePred Punctuator := fun _ => inferInstanceAs (Decidable (_ ∈ _))
