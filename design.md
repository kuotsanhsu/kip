# Design Discipline

## Guards Before Assumptions
- Never hardcode values that depend on external configuration, build metadata, or compiler conventions (such as package names or mangled symbol prefixes like `lp_kip_`); extract them programmatically from the source of truth.
- When a hardcoded constant is unavoidable (e.g., for legacy compatibility), guard it with a compile-time or test-time check against the programmatically extracted value so drift fails immediately.

## Three-Layer Architecture (Core / Middle / Outer)
Separate programs and libraries into three explicit layers:

1. **Core (no panics, `Prop`-guarded, ideally zero-allocation)**
   - All preconditions—including input validity and working-memory bounds (e.g., `a.size < USize.size`, `ByteArray.IsValidUTF8`)—are declared as `Prop` arguments passed in by the caller.
   - No partial operations (`!`, `panic!`, `unreachable!`, `back!`, `getLast!`).
   - Illegal states are unrepresentable in types (prefer sum types over flat boolean flag records with after-the-fact checks).

2. **Middle (decidable validation, no panics, typed exceptions)**
   - A decidable, ideally zero-allocation fragment that validates raw inputs into the core's proof-carrying types (e.g., `Utf8.Source.check : ByteArray → Except Utf8.Error Utf8.Source`, `Cli.Command.parse`).
   - Still no panics; rejected inputs are signaled through structured `Except` values.

3. **Outer (OS/syscall plumbing, allocation, panics allowed only if unavoidable)**
   - Handles file descriptors, `argv`, environment, signals, memory allocation, and full `errno` / `IO.Error` mapping, transforming raw `ByteArray`s into validated inputs for the middle layer.
   - Any boundary parser (fd, `argv`, signal) should itself follow its own core/middle/outer split to contain exceptions, panics, and allocation. Prefer composing typed library objects in-process over passing strings across processes.

## Pull Between Phases, Emit to the Outside
- A translation phase pulls from the one before it (`next?`, `Phase3.element`): the later phase decides how the earlier one reads, as header names only in `#include` (6.10.2), which is phase 4's to know.
- Who only looks on (a dump, a trace, a test, a count) is given each piece: one loop, with `emit : Event ρ → m Unit` in any monad `m` (`Phase3.run`). Doing nothing, in `Id`, compiles to nothing.
- Pass `emit` as an argument, not through a class: one monad has many uses for an event, and of two instances for it Lean takes the later, silently.
- Say what is emitted as a list, and prove that the loop emits it (`Phase3.events`, `Phase3.run_eq`), without the monad laws, which core does not give for `IO`. What holds of the list then holds for every `emit`.
- IO is only in `Cli`, `Main` and the tools. `C17.Example.Layers` fails if a module of the core names it.
- Examples and the fuzzer run the loop that ships (`Utf8.Source.collect`), not a copy of it.

## Output as the Inverse of a Parser
- Model output symmetrically to input: typed output records in the core, a pure `encode : Record → ByteArray` paired with a pure `decode : ByteArray → Except ParseError Record` (spec/impl/model with round-trip laws), and buffered OS writes with explicit error propagation and flushing in the outer layer.

## Where Testing Belongs & Documenting Runtime Limits
- Proofs cover the core and middle layers; **testing targets the outer layer**—OS/filesystem `errno` paths (`ENOENT`, `EACCES`, `EISDIR`), `ENOSPC` (`/dev/full`), `SIGPIPE`/`EPIPE`, concurrent writes (`O_APPEND` atomicity), and abnormal termination (`SIGINT`/`SIGTERM`).
- Where zero-allocation or complete panic-freedom is not achievable in Lean 4 (e.g., `ByteArray` input buffers, `List Char` lexeme reads, `Array` growth, or fallback boxing), state those exceptions explicitly in comments/docstrings and guard them with tests (`#guard_no_alloc`) and IR/instruction benchmarks (`c17bench ir`, `c17bench instr`).
