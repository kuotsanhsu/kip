import Cli.Args
import C17.Impl.Scan

/-! # `c17scan`, specified

The command line of `c17scan`, the record it fills in (`Invocation`), and the functions it runs.
`Main` routes a parsed `Invocation` to `scanFile` or `validateFile`; everything printed is built by
the pure functions `summaryLine`, `behaviorLine` and `errorLine`, which `C17.Example.Cli` checks. -/

namespace C17Scan

/-- What `c17scan` was asked to do. -/
structure Invocation where
  dump : Bool := false
  model : Bool := false
  time : Bool := false
  validate : Bool := false
  files : Array String := #[]
  deriving Repr, BEq

/-- **Constraint**: `--validate-only` reads no lexemes, so it takes neither `--dump` nor `--model`;
it always prints times, so `--time` adds nothing either. -/
def Invocation.check (i : Invocation) : Except String Invocation :=
  if i.validate && (i.dump || i.model || i.time) then
    .error "--validate-only takes no --dump, --model or --time"
  else .ok i

def model : String := "\
Each FILE is read as bytes and checked as UTF-8; ill-formed UTF-8 stops that file at the first
byte that starts no character. A valid file goes through translation phases 1 to 3: trigraph
sequences replaced, lines spliced, then white space, comments and preprocessing tokens. Phase 3
runs the fast path, proved equal to the verified lexers; --model runs the verified lexers alone,
and prints exactly the same.

Output, for each FILE in order, on standard output:
PATH: B bytes, L lines, T preprocessing tokens, C comments, W white-space runs
followed by one line per undefined behavior found, in the order found, indented by two spaces:
  LINE:OFFSET: NAME (REFERENCE)
LINE counts physical lines from 0, OFFSET counts bytes from 0, NAME is the `Behavior`, as
`Behavior.quoteOther`, and REFERENCE its clause of ISO/IEC 9899:2018. With --time the first line
ends in `, MS ms`: without it, the output depends on nothing but the files and the options. With
--dump, every comment and preprocessing token comes first, one per line, as
LINE:OFFSET LENGTH KIND \"TEXT\"; white space is counted, not printed.

With --validate-only, each FILE is only checked as UTF-8, by kip's validator and by Lean's, and
timed: PATH: B bytes; ours VALID (MS ms, R MB/s), core VALID (MS ms, R MB/s), each VALID
`true` or `false`.

A FILE that cannot be read, is not UTF-8 or is too large is reported on standard error, as
PATH:LINE: invalid UTF-8 at byte I, PATH: too large, or PATH: the system's message; the other
files are still read. Exit status: 0 if every FILE was read and is UTF-8, 1 if one was not, 2
for a usage error."

/-- The command line, from which parsing and `--help` are derived. -/
def command : Cli.Command Invocation where
  name := "c17scan"
  summary := "Translation phases 1 to 3 of C17 (ISO/IEC 9899:2018) over source files."
  model := model
  init := {}
  opts := [
    .flag "dump" "print every lexeme before the report" fun i => { i with dump := true },
    .flag "model" "run the verified lexers alone, not the fast path"
      fun i => { i with model := true },
    .flag "time" "end each summary line with the time taken" fun i => { i with time := true },
    .flag "validate-only" "only check each FILE as UTF-8, timed against Lean's validator"
      fun i => { i with validate := true }]
  args := { value := "FILE", min := 1, help := "source files, read in order",
            add := fun i f => .ok { i with files := i.files.push f } }
  check := Invocation.check

/-! ## What is printed -/

/-- The first line of a file's report. -/
def summaryLine (path : String) (bytes : Nat) (st : Stats) (ms? : Option Nat) : String :=
  s!"{path}: {bytes} bytes, {st.lines} lines, {st.tokens} preprocessing tokens, \
    {st.comments} comments, {st.spaces} white-space runs\
    {match ms? with | some ms => s!", {ms} ms" | none => ""}"

/-- One undefined behavior of a report. -/
def behaviorLine (line offset : Nat) (b : Behavior) : String :=
  s!"  {line}:{offset}: {b.name} ({b.ref})"

/-- Why a file was not read. -/
inductive FileError where
  | malformed (line byte : Nat)
  | tooLarge
  | io (message : String)

def errorLine (path : String) : FileError → String
  | .malformed line byte => s!"{path}:{line}: invalid UTF-8 at byte {byte}"
  | .tooLarge => s!"{path}: too large"
  | .io m => s!"{path}: {(m.splitOn "\n").headD m}"

/-! ## What is run -/

/-- The bytes of `path`, or why they could not be read. -/
def readFile (path : String) : IO (Except FileError ByteArray) := do
  try return .ok (← IO.FS.readBinFile path)
  catch e => return .error (.io (toString e))

/-- Phases 1 to 3 over one file, printed as `model` says; `false` if it could not be read. -/
def scanFile (dump model time : Bool) (path : String) : IO Bool := do
  let t₀ ← IO.monoMsNow
  match ← readFile path with
  | .error e => IO.eprintln (errorLine path e); return false
  | .ok a =>
    match Utf8.Source.check a with
    | .error (.malformed i) =>
      IO.eprintln (errorLine path (.malformed (LineCounter.advance a {} i.toUSize).line i))
      return false
    | .error .tooLarge => IO.eprintln (errorLine path .tooLarge); return false
    | .ok s =>
      let st : Stats :=
        if endsBadly a then { undefined := #[((LineCounter.advance a {} a.usize).line, a.size,
          .sourceFileEnd)] } else {}
      let st ← FiniteStream.scanPhase2 s dump model st
      let ms? ← if time then some <$> ((· - t₀) <$> IO.monoMsNow) else pure none
      IO.println (summaryLine path a.size st ms?)
      for (line, offset, b) in st.undefined do IO.println (behaviorLine line offset b)
      return true

/-- `x` nanoseconds as milliseconds with two decimals. -/
def msOf (ns : Nat) : String :=
  let f := toString (ns / 10000 % 100)
  s!"{ns / 1000000}.{"".pushn '0' (2 - f.length)}{f}"

/-- One file checked as UTF-8 by kip's validator and by Lean's, each timed once; `false` if it could
not be read or kip's validator rejects it. -/
def validateFile (path : String) : IO Bool := do
  match ← readFile path with
  | .error e => IO.eprintln (errorLine path e); return false
  | .ok a =>
    let t₀ ← IO.monoNanosNow
    let err? := Utf8.firstError? a
    let t₁ ← IO.monoNanosNow
    let coreOk := a.validateUTF8
    let t₂ ← IO.monoNanosNow
    let mbps (ns : Nat) : Nat := if ns == 0 then 0 else a.size * 1000 / ns
    IO.println s!"{path}: {a.size} bytes; ours {err?.isNone} ({msOf (t₁ - t₀)} ms, \
      {mbps (t₁ - t₀)} MB/s), core {coreOk} ({msOf (t₂ - t₁)} ms, {mbps (t₂ - t₁)} MB/s)"
    return err?.isNone

/-- `f` over every file, in order: status 0 if it returned `true` for all, else 1. -/
def forFiles (files : Array String) (f : String → IO Bool) : IO UInt32 := do
  let mut ok := true
  for path in files do
    ok := (← f path) && ok
  return if ok then 0 else 1

end C17Scan
