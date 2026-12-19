import Bench.Cli

/-! # `c17bench`: benchmarks for `c17scan`

Each command, its arguments and what it does are specified in `Bench.Cli` (also printed by
`c17bench COMMAND --help`); `main` only routes. -/

def main (args : List String) : IO UInt32 :=
  Cli.Program.run {
    name := "c17bench"
    summary := "Benchmarks for c17scan: generated cases, the branches that read them, and runners."
    subs := [⟨Bench.genCmd, Bench.gen⟩, ⟨Bench.listCmd, Bench.list⟩,
      ⟨Bench.profileCmd, Bench.profileRun⟩, ⟨Bench.instrCmd, Bench.instr⟩,
      ⟨Bench.wallCmd, Bench.wall⟩, ⟨Bench.dumpCmd, Bench.dumpRun⟩,
      ⟨Bench.buildCmd, Bench.build⟩, ⟨Bench.shrinkCmd, Bench.shrink⟩, ⟨Bench.irCmd, Bench.ir⟩,
      ⟨Bench.readsCmd, Bench.readsRun⟩, ⟨Bench.elabCmd, Bench.elabRun⟩,
      ⟨Bench.fuzzCmd, Bench.fuzzRun⟩] } args
