module

public import C17.Impl.Phase3
public import C17.Impl.FastPath
public import C17.Impl.Model

/-! # Translation phases 1 to 3 over a file

`Utf8.Source.phase3`: `Phase3.run` over the stream of phases 1 and 2, with the undefined behavior that
phase 2 shows at the end of the file. The loop itself, in `C17.Impl.Phase3`, waits for neither kind of
phase 3 that `c17scan` runs, the fast path and the verified lexers alone; it is compiled here for
both, for the counts alone (`Utf8.Source.count`), and for another `emit` where that is passed. -/

namespace FiniteStream

/-- Phase 3 over phases 1 and 2 runs as the fast path, which falls back on the verified lexers. -/
@[inline]
public
instance {s : Utf8.Source} : Phase3 (Phase2 s) := Phase2.fast Phase2.space Phase2.element? fun _ _ => rfl

end FiniteStream

namespace Utf8.Source

open FiniteStream

/-- **UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`, if the file shows it, at its end. -/
public
def phase2Undefined (s : Utf8.Source) : Array (Nat × Nat × Behavior) :=
  if endsBadly s.bytes then #[((LineCounter.advance s.bytes {} s.usize).line, s.bytes.size, .sourceFileEnd)] else #[]

/-- Phases 1 to 3, each piece that phase 3 reads given to `emit`: by the fast path, or with `model` by
the verified lexers alone. -/
@[specialize]
public
def phase3 {m : Type → Type} [Monad m] (s : Utf8.Source) (model : Bool) (emit : Phase3.Event (Phase2 s) → m Unit) :
    m Stats :=
  if model then @Phase3.run _ _ _ _ _ Phase2.model s.bytes emit .start {} (Phase2.start s) 0 0 0 s.phase2Undefined
  else Phase3.run s.bytes emit .start {} (Phase2.start s) 0 0 0 s.phase2Undefined

/-- `phase3`, for the counts alone. -/
public
def count (s : Utf8.Source) (model : Bool) : Stats := Id.run $ s.phase3 model fun _ => pure ()

end Utf8.Source
