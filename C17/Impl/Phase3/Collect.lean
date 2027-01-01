module

public import C17.Impl.Phase3.Source

/-! # Phases 1 to 3, collected

For tests and the fuzzer, which so run the loop that `c17scan` runs. `c17scan` itself keeps no pieces
and does not import this. That these are the pieces of the specification is
`Utf8.Source.collect_eq`, in `C17.Proof.Phase3`. -/

open FiniteStream

/-- What phases 1 to 3 count and every piece that they emit. -/
public
def Utf8.Source.collect (s : Utf8.Source) (model : Bool) : Stats × Array (Phase3.Event (Phase2 s)) :=
  s.phase3 (m := StateM _) model (fun e => modify (·.push e)) |>.run #[]
