module

public import C17.Impl.Scan
public import C17.Impl.FastPath
public import C17.Impl.Model

/-! # The scan loops over phases 1 and 2

Compiled here for each kind of phase 3 that `c17scan` runs: the fast path and the verified lexers
alone. The loops themselves, in `C17.Impl.Scan`, wait for neither. -/

namespace FiniteStream

/-- Phase 3 over phases 1 and 2 runs as the fast path, which falls back on the verified lexers. -/
@[inline]
public
instance {s : Utf8.Source} : Phase3 (Phase2 s) := Phase2.fast Phase2.space Phase2.element? fun _ _ => rfl

/-- Phase 3 over phases 1 and 2: the fast path, or with `model` the verified lexers alone. -/
public
def scanPhase2 (s : Utf8.Source) (dump model : Bool) (st : Stats) : IO Stats :=
  if dump then
    if model then @scanDump _ _ _ Phase2.model s.bytes .start {} (Phase2.start s) st
    else scanDump s.bytes .start {} (Phase2.start s) st
  else
    if model then
      pure (@scanPure _ _ _ Phase2.model s.bytes .start {} (Phase2.start s)
        st.spaces st.tokens st.comments st.undefined)
    else
      pure (scanPure s.bytes .start {} (Phase2.start s)
        st.spaces st.tokens st.comments st.undefined)

end FiniteStream
