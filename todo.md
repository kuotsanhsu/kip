```lean
-- orElse for runN
fun s n => f.runN s n <|> (sat p).runN s n
```

Simplify the macro `char_ranges`.

More use cases for `Option.casesEq`.

Replace ad-hoc constructs with builtins.

Reverse `StepRel.eq` to eliminate `Eq.symm`.

`nonOtherRunN` suggest reordering the args of `FiniteStream.Lexer.preprocessingToken.step`.

Clean the mess in `nonOtherRunN_eq`.

## Output as the Inverse of a Parser (`Cli/Scan.lean` + `C17/Impl/Scan.lean`)
- Define typed output record structures (`Summary`, `BehaviorEntry`, `DumpEntry`, `ErrorEntry`) instead of interpolating directly into `String` / `IO.println`.
- Implement a pure `encode : Record → ByteArray` (with an explicit escaping rule for paths containing `:` or `\n` and for dump text) paired with a pure `decode : ByteArray → Except ParseError Record` and a round-trip proof (`decode (encode r) = .ok r` on valid records).
- Buffer encoded records in the outer layer and write via `stdout.write` + explicit `stdout.flush`, propagating write errors (`ENOSPC`, `EPIPE`) to the exit status.
- Add outer-layer tests for output under `/dev/full` (`ENOSPC`), piped truncation (`SIGPIPE`/`EPIPE`), concurrent `O_APPEND` writes (no torn lines), and mid-dump signal termination (`SIGINT`/`SIGTERM`).
