module

public import C17.Spec.PreprocessingToken
public import C17.Decidable.Characters

@[expose] public section

instance : DecidablePred Nondigit := fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance : DecidablePred Sign := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred HChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred QChar := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred Punctuator := fun _ => inferInstanceAs (Decidable (_ ∈ _))
