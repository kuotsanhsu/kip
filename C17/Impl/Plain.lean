module

public import C17.Impl.Plain.Pred
public import C17.Impl.Plain.Classes
public import C17.Impl.Plain.Punct

/-! # Plain bytes, for the fast path

Barrel module re-exporting `Plain.Pred`, `Plain.Classes`, and `Plain.Punct` so Lake compiles the
`decide +kernel` proof halves in parallel across cores. -/
