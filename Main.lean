import Cli.Scan

/-! # `c17scan`

The command line and what each mode does are specified in `Cli.Scan` (`C17Scan.model`, also printed
by `c17scan --help`); `main` only routes. -/

def main (args : List String) : IO UInt32 :=
  C17Scan.command.run args fun i =>
    if i.validate then C17Scan.forFiles i.files C17Scan.validateFile
    else C17Scan.forFiles i.files (C17Scan.scanFile i.dump i.model i.time)
