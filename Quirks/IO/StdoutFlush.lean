/-! # Buffered `stdout` Silently Swallows `ENOSPC` / `EIO` on Exit

When `stdout` is redirected to a regular file or device (anything other than a TTY), `libc`
switches `FILE *stdout` from line-buffered to fully block-buffered (typically 4–8 KiB).

## The bug

If a program prints less than one buffer's worth of output via `IO.println` and returns `0`
without flushing:

1. `IO.println` copies bytes into `libc`'s userspace `stdout` buffer and returns `()` without
   issuing a `write(2)` syscall.
2. `main` returns `0`, and Lean's runtime exits via `exit(3)`.
3. `libc`'s `atexit` cleanup flushes `FILE *stdout`; `write(2)` fails with `ENOSPC` (or `EIO`),
   but `exit(3)` discards flush errors and terminates the process with exit status `0`.

The caller sees exit status `0` even though zero bytes were written.

## The fix

Call `(← IO.getStdout).flush` before returning from `main` (or at the end of the outer-layer output
driver, as `C17Scan.forFiles` does). `IO.FS.Stream.flush` calls `fflush(stdout)` while Lean's `IO`
error handling is still active, throwing an `IO.Error` (`resource exhausted (error code: 28,
no space left on device)`) that the CLI catches, reports on `stderr`, and converts to exit status `1`.

## Reproducing

On Linux (where `/dev/full` always returns `ENOSPC` on `write(2)`):

```sh
# Bug: exits 0 despite ENOSPC
lake env lean --run Quirks/IO/StdoutFlush.lean no-flush >/dev/full; echo "exit=$?"

# Fixed: prints ENOSPC diagnostic to stderr and exits 1
lake env lean --run Quirks/IO/StdoutFlush.lean flush >/dev/full; echo "exit=$?"
```

## Outer-layer lesson

No pure Lean proof or in-memory test can catch this: `IO.println` never observes an error until
`fflush` crosses the `libc`/kernel syscall boundary. Outer-layer shell tests (`scripts/test_outer.sh`,
`make test-outer`) targeting `/dev/full`, `SIGPIPE`, and `errno` conditions are required to guard
this boundary (see `design.md`). -/

namespace Quirks.IO.StdoutFlush

/-- Prints a short line without flushing: when redirected to `/dev/full`, `libc` swallows the
`ENOSPC` flush error during `exit(3)` and the process exits `0`. -/
def noFlush : IO UInt32 := do
  IO.println "hello"
  return 0

/-- Prints a short line and explicitly flushes `stdout`: when redirected to `/dev/full`, `flush`
raises `IO.Error` (`ENOSPC`), which is reported to `stderr` with exit status `1`. -/
def withFlush : IO UInt32 := do
  try
    IO.println "hello"
    (← IO.getStdout).flush
    return 0
  catch e =>
    IO.eprintln s!"flush error: {e}"
    return 1

end Quirks.IO.StdoutFlush

def main (args : List String) : IO UInt32 :=
  match args with
  | ["no-flush"] => Quirks.IO.StdoutFlush.noFlush
  | ["flush"] => Quirks.IO.StdoutFlush.withFlush
  | _ => do
    IO.eprintln "usage: lake env lean --run Quirks/IO/StdoutFlush.lean (no-flush | flush)"
    return 2
