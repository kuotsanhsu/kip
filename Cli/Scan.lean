module

public import Cli.Args
public import C17.Impl.Scan.Phase2

/-! # `c17scan`, specified

The command line of `c17scan`, its raw parsed options (`Raw`), its validated middle-layer `Action`
(making illegal flag combinations and empty file lists unrepresentable), and the outer-layer
functions it runs. `Main` routes a validated `Action` to `scanFile` or `validateFile`. This is where
IO is: `C17` has none (`C17.Example.Layers`). What `scanFile` prints is built by the pure functions
`summaryLine`, `lexemeLine`, `behaviorLine` and `errorLine`, which `C17.Example.Cli` checks; that it
prints them is for `scripts/test_outer.sh`. -/

public section

namespace C17Scan

/-- Raw options accumulated while parsing the command line. -/
structure Raw where
  dump : Bool := false
  model : Bool := false
  time : Bool := false
  validate : Bool := false
  files : Array String := #[]

/-- What `c17scan` does with each file: validate UTF-8 only, or run phases 1 to 3. -/
inductive Mode where
  | validate
  | scan (dump model time : Bool)
  deriving BEq

/-- A validated `c17scan` invocation: mutually exclusive mode and non-empty file list. -/
structure Action where
  mode : Mode
  files : { files : Array String // 0 < files.size }

instance : BEq Action where
  beq a b := a.mode == b.mode && a.files.val == b.files.val

/-- **Middle-layer validation**: `--validate-only` reads no lexemes, so it takes neither `--dump`
nor `--model`; it always prints times, so `--time` adds nothing either. At least one file is
required. -/
def Raw.check (r : Raw) : Except String Action :=
  if r.validate && (r.dump || r.model || r.time) then
    .error "--validate-only takes no --dump, --model or --time"
  else if h : 0 < r.files.size then
    .ok {
      mode := if r.validate then .validate else .scan r.dump r.model r.time
      files := ⟨r.files, h⟩
    }
  else .error "expects at least 1 FILE"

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
def command : Cli.Command Raw where
  name := "c17scan"
  summary := "Translation phases 1 to 3 of C17 (ISO/IEC 9899:2018) over source files."
  model := model
  init := {}
  opts := [
    .flag "dump" "print every lexeme before the report" ({ · with dump := true }),
    .flag "model" "run the verified lexers alone, not the fast path" ({ · with model := true }),
    .flag "time" "end each summary line with the time taken" ({ · with time := true }),
    .flag "validate-only" "only check each FILE as UTF-8, timed against Lean's validator"
      ({ · with validate := true })]
  args := { value := "FILE", min := 1, help := "source files, read in order",
            add := fun r f => .ok { r with files := r.files.push f } }
  check := fun r => r.check *> .ok r

/-- Parse and validate a command line into `Action` (or `.help`). -/
def parse (args : List String) : Except String (Cli.Parsed Action) :=
  command.parse args >>= fun
    | .help => .ok .help
    | .run r => .run <$> r.check

/-! ## What is printed -/

/-- The first line of a file's report. -/
def summaryLine (path : String) (bytes : Nat) (st : Stats) (ms? : Option Nat) : String :=
  s!"{path}: {bytes} bytes, {st.lines} lines, {st.tokens} preprocessing tokens, \
    {st.comments} comments, {st.spaces} white-space runs\
    {ms?.elim "" (s!", {·} ms")}"

/-- One lexeme of a dump. -/
def lexemeLine (line offset bytes : Nat) (kind : FiniteStream.Element.Kind) (text : String) : String :=
  s!"{line}:{offset} {bytes} {kind.name} {text.quote}"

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
  catch e => return .error $ .io $ toString e

/-- What `--dump` does with a piece that phase 3 reads: a comment or preprocessing token is printed,
with its physical line, counted on from the one before. -/
def dumpEvent {s : Utf8.Source} : FiniteStream.Phase3.Event (FiniteStream.Phase2 s) → StateT LineCounter IO Unit
  | { kind? := none, .. } => pure ()
  | e@{ kind? := some kind, start, after, .. } => do
    let i := FiniteStream.byteOffset start
    let lc := (← get).advance s.bytes i
    set lc
    IO.println $ lexemeLine lc.line i.toNat ((FiniteStream.byteOffset after).toNat - i.toNat) kind e.text

/-- Phases 1 to 3 over one file, printed as `model` says; `false` if it could not be read. -/
def scanFile (dump model time : Bool) (path : String) : IO Bool := do
  let t₀ ← IO.monoMsNow
  match ← readFile path with
  | .error e => IO.eprintln $ errorLine path e; return false
  | .ok a =>
    match Utf8.Source.check a with
    | .error (.malformed i) =>
      IO.eprintln $ errorLine path $ .malformed (LineCounter.advance a {} i.toUSize).line i
      return false
    | .error .tooLarge => IO.eprintln $ errorLine path .tooLarge; return false
    | .ok s =>
      let st ← if dump then (s.phase3 model dumpEvent).run' {} else pure (s.count model)
      let ms? ← if time then some <$> ((· - t₀) <$> IO.monoMsNow) else pure none
      IO.println $ summaryLine path a.size st ms?
      for (line, offset, b) in st.undefined do IO.println $ behaviorLine line offset b
      return true

/-- `ns` nanoseconds as milliseconds with two decimals. -/
def msOf (ns : Nat) : String := Cli.decimal (ns / 10000) 2

/-- One file checked as UTF-8 by kip's validator and by Lean's, each timed once; `false` if it could
not be read or kip's validator rejects it. -/
def validateFile (path : String) : IO Bool := do
  match ← readFile path with
  | .error e => IO.eprintln $ errorLine path e; return false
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
  let ok ← files.foldlM (init := true) fun ok path => return (← f path) && ok
  (← IO.getStdout).flush
  return if ok then 0 else 1

end C17Scan

end
