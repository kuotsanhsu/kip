module

import Cli.Scan

/-! # `c17scan`

The command line and what each mode does are specified in `Cli.Scan` (`C17Scan.model`, also printed
by `c17scan --help`); `main` only routes a validated `C17Scan.Action`. -/

public
def main (args : List String) : IO UInt32 :=
  C17Scan.command.runWith args C17Scan.Raw.check fun
    | { mode := .validate, files } => C17Scan.forFiles files.val C17Scan.validateFile
    | { mode := .scan dump model time, files } =>
      C17Scan.forFiles files.val $ C17Scan.scanFile dump model time
