import Cli.Args
import Bench.Gen
import Bench.Profile
import Bench.Run
import Bench.Shrink
import Bench.Fuzz
import Bench.Ir
import Bench.Reads
import Bench.Elab
import Std.Data.HashMap

/-! # `c17bench`, specified

One record and one `Cli.Command` per subcommand, each with its specification (`model`, printed by
`c17bench COMMAND --help`), and the function that runs it. `Bench.Main` only routes. -/

namespace Bench

open Cli (decimal padLeft padRight)

/-- The cases a command reads: every file of `dir` whose name contains `only`, by name. -/
structure Corpus where
  dir : System.FilePath := ".lake/bench/cases"
  only : String := ""

def Corpus.files (c : Corpus) : IO (Array System.FilePath) := do
  let entries ← c.dir.readDir
  let files := entries.filter (·.fileName.contains c.only) |>.map (·.path)
  return files.qsort (·.toString < ·.toString)

/-- `--dir` and `--only`, for a record with a `Corpus`. -/
def corpusOpts {α} (get : α → Corpus) (set : α → Corpus → α) : List (Cli.Opt α) :=
  [.text "dir" "DIR" "the directory of the cases (.lake/bench/cases)"
     fun a d => set a { get a with dir := d },
   .text "only" "TEXT" "only the cases whose name contains TEXT"
     fun a t => set a { get a with only := t }]

def corpusModel : String := "\
The cases are the files of DIR, in the order of their names, that --only keeps: those that
`c17bench gen` writes, and any other file put there (SQLite's amalgamation, say)."

/-- A build's label in tables: `NAME` for `…/NAME/.lake/build/bin/c17scan`, `DIR/c17scan` for
another file named `c17scan`, else the file's name. -/
def label (bin : String) : String :=
  match ((bin.splitOn "/").filter (· ≠ "")).reverse with
  | _ :: _ :: _ :: ".lake" :: name :: _ => name
  | "c17scan" :: dir :: _ => s!"{dir}/c17scan"
  | last :: _ => last
  | [] => bin

/-! ## `gen` -/

structure GenArgs where
  corpus : Corpus := {}
  size : Nat := 1 <<< 20

def genCmd : Cli.Command GenArgs where
  name := "c17bench gen"
  summary := "write the cases: one file per family"
  model := "\
Writes DIR/FAMILY for each family whose name contains TEXT (`c17bench list` names them), and
prints `N cases, B bytes in DIR, MS ms`. A case is the text its family generates until it has
BYTES bytes, from a seed taken from the family's name: the same family and BYTES give the same
bytes on every run and every machine. edge_bad_utf8 then ends in a byte that starts no character."
  init := {}
  opts := corpusOpts (·.corpus) ({ · with corpus := · }) ++
    [.nat "size" "BYTES" "the size of each case (1048576)" ({ · with size := · })]

def gen (a : GenArgs) : IO UInt32 := do
  IO.FS.createDirAll a.corpus.dir
  let t₀ ← IO.monoNanosNow
  let mut total := 0
  let mut cases := 0
  for f in families do
    if f.name.contains a.corpus.only then
      let bytes := generate f a.size
      IO.FS.writeBinFile (a.corpus.dir / f.name) bytes
      total := total + bytes.size
      cases := cases + 1
  let ms := ((← IO.monoNanosNow) - t₀) / 1000000
  IO.println s!"{cases} cases, {commas total} bytes in {a.corpus.dir}, {ms} ms"
  return 0

/-! ## `list` -/

def listCmd : Cli.Command Unit where
  name := "c17bench list"
  summary := "name the families and what each is for"
  model := "Prints one line per family: its name and what its cases exercise."
  init := ()

def list (_ : Unit) : IO UInt32 := do
  for f in families do IO.println s!"{padRight f.name 22} {f.doc}"
  return 0

/-! ## `profile` -/

structure ProfileArgs where
  corpus : Corpus := {}
  check : Bool := false

def profileCmd : Cli.Command ProfileArgs where
  name := "c17bench profile"
  summary := "which branch of the fast path reads each lexeme, per case"
  model := corpusModel ++ "\n\n\
Each case is scanned in this process, by the fast path, and each lexeme counted under the branch
of `Phase2.elementK` that reads it, as its tracepoints report it: the line of a
case is its number of lexemes, the share the fast path read to the end, and the four commonest
branches (share of lexemes / share of bytes). A case that is not UTF-8 prints why; only
edge_bad_utf8 may. With --check, each family must reach its share in `Bench.expectations`, as a
validator checks a test's constraints: the line ends in `ok` or `FAIL`, and the exit status is 1
if one fails."
  init := {}
  opts := corpusOpts (·.corpus) ({ · with corpus := · }) ++
    [.flag "check" "check each family against its expected branches" ({ · with check := true })]

def profileRun (a : ProfileArgs) : IO UInt32 := do
  let mut failed := 0
  IO.println s!"{padRight "case" 22} lexemes  fast%  top routes (share of lexemes, of bytes)"
  for path in ← a.corpus.files do
    let name := path.fileName.getD ""
    match profile (← IO.FS.readBinFile path) with
    | .error e =>
      let ok := isBadUtf8 name
      IO.println s!"{padRight name 22} {e}{if ok then "" else "  FAIL"}"
      unless ok do failed := failed + 1
    | .ok pr =>
      if isBadUtf8 name then
        failed := failed + 1
        IO.println s!"{padRight name 22} unexpected valid UTF-8{if a.check then "  FAIL" else ""}"
      else
        let lex := pr.lexemes.foldl (· + ·) 0
        let fast := Route.all.foldl (fun n r => if r.fast then n + pr.getLex r else n) 0
        let bytes := pr.bytes.foldl (· + ·) 0
        let share (n total : Nat) := n * 100 / max total 1
        let top := (Route.all.qsort fun r s => pr.getLex r > pr.getLex s).toList
        let tops := (top.take 4).filter (pr.getLex · > 0) |>.map fun r =>
          s!"{r.name} {share (pr.getLex r) lex}%/{share (pr.getBytes r) bytes}%"
        let verdict ← match expectations.find? (·.1 == name) with
          | some (_, rs, want) =>
            let got := pr.percent rs
            if got ≥ want then pure s!"  ok {rs.map Route.name} {got}% ≥ {want}%"
            else do failed := failed + 1; pure s!"  FAIL {rs.map Route.name} {got}% < {want}%"
          | none => pure ""
        let fastShare := padLeft (toString $ share fast lex) 4
        IO.println s!"{padRight name 22} {padLeft (commas lex) 9} {fastShare}%  \
          {", ".intercalate tops}{if a.check then verdict else ""}"
  return if a.check && failed > 0 then 1 else 0

/-! ## `instr` -/

structure BuildsArgs where
  corpus : Corpus := {}
  bins : Array String := #[]
  runs : Nat := 11

def binsArg (min : Nat) (max : Option Nat) : Cli.Positionals BuildsArgs :=
  { value := "BIN", min, max, help := "c17scan builds; the last is compared with the first",
    add := fun a b => .ok { a with bins := a.bins.push b } }

def instrCmd : Cli.Command BuildsArgs where
  name := "c17bench instr"
  summary := "instructions each build executes, fast path and --model (callgrind)"
  model := corpusModel ++ "\n\n\
For each case and each mode (the fast path, then --model), each BIN runs once under valgrind's
callgrind, which counts the instructions it executes: the same count on every run, so a change
that should not slow anything down is checked by it. The first line, `(startup)`, is each BIN on an
empty file: what a run costs before it reads a byte, included in every other line. Each line gives
the counts and the change of the last BIN from the first; the last lines, the geometric mean of
the changes in each mode.
Needs `valgrind` on the PATH."
  init := {}
  opts := corpusOpts (·.corpus) ({ · with corpus := · })
  args := binsArg 1 none

def instr (a : BuildsArgs) : IO UInt32 := do
  let heads := a.bins.toList.map fun b => padLeft (label b) 15
  IO.println s!"{padRight "case" 22} mode  {" ".intercalate heads}    change"
  -- What each build costs before it reads a byte: counted in every line below.
  let startup ← IO.FS.withTempFile fun _ empty => a.bins.mapM fun b =>
    instructions b #[empty.toString]
  IO.println s!"{padRight "(startup)" 22} {padRight "" 5} \
    {" ".intercalate $ startup.toList.map fun c => padLeft (commas c) 15}"
  let mut logs : Array (Array Float) := #[#[], #[]]
  for path in ← a.corpus.files do
    for (mode, extra, k) in [("fast", #[], 0), ("model", #["--model"], 1)] do
      let counts ← a.bins.mapM fun b => instructions b (extra.push path.toString)
      let r := (counts.back?.getD 0).toFloat / (max (counts[0]?.getD 1) 1).toFloat
      logs := logs.modify k (·.push r.log)
      IO.println s!"{padRight (path.fileName.getD "") 22} {padRight mode 5} \
        {" ".intercalate $ counts.toList.map fun c => padLeft (commas c) 15}  \
        {padLeft (signedPercent r) 7}"
  for (mode, k) in [("fast", 0), ("model", 1)] do
    let ls := logs[k]?.getD #[]
    if ls.size > 0 then
      let mean := Float.exp $ ls.foldl (· + ·) 0 / ls.size.toFloat
      IO.println s!"geometric mean, {mode}: {signedPercent mean}"
  return 0

/-! ## `wall` -/

def wallCmd : Cli.Command BuildsArgs where
  name := "c17bench wall"
  summary := "wall time of each build, interleaved runs"
  model := corpusModel ++ "\n\n\
For each case and each mode, every BIN runs N times, the BINs taking turns so that a slower moment
of the machine falls on all of them; each line gives each BIN's minimum and median in
milliseconds. Wall time also measures where the code lands in memory: single cases move by several
per cent between builds that differ in nothing they run, so `instr` decides."
  init := {}
  opts := corpusOpts (·.corpus) ({ · with corpus := · }) ++
    [.nat "runs" "N" "runs of each BIN on each case and mode (11)" ({ · with runs := · })]
  args := binsArg 1 none
  check := fun a => if a.runs == 0 then .error "--runs must be at least 1" else .ok a

def wall (a : BuildsArgs) : IO UInt32 := do
  for path in ← a.corpus.files do
    for (mode, extra) in [("fast", #[]), ("model", #["--model"])] do
      let mut times : Array (Array Nat) := .replicate a.bins.size #[]
      for _ in [0:a.runs] do
        for h : i in [0:a.bins.size] do
          times := times.modify i (·.push (← wallTime a.bins[i] (extra.push path.toString)))
      let cells := times.toList.map fun ts =>
        let ts := ts.qsort (· < ·)
        let lo := ts[0]?.getD 0 / 1000
        let med := ts[ts.size / 2]?.getD 0 / 1000
        s!"{padLeft (decimal lo 3) 8} {padLeft (decimal med 3) 8} ms"
      IO.println s!"{padRight (path.fileName.getD "") 22} {padRight mode 5} min/median \
        {" | ".intercalate cells}"
  return 0

/-! ## `dump` -/

def dumpCmd : Cli.Command BuildsArgs where
  name := "c17bench dump"
  summary := "compare two builds' `--dump` output on every case, both modes"
  model := corpusModel ++ "\n\n\
For each case and each mode, both BINs run with --dump; their outputs, standard error after
standard output, are compared byte for byte, with the last `, N ms` of a line left out (the time
that builds older than `c17scan --time` print). Prints each case and mode that differ, then
`dumps: identical` with exit status 0, or `dumps: N differ` with exit status 1."
  init := {}
  opts := corpusOpts (·.corpus) ({ · with corpus := · })
  args := binsArg 2 (some 2)

def dumpRun (a : BuildsArgs) : IO UInt32 := do
  let #[x, y] := a.bins | return 2
  let mut differ := 0
  for path in ← a.corpus.files do
    for extra in [#[], #["--model"]] do
      let args := extra.push path.toString
      if (← dump x args) != (← dump y args) then
        IO.println s!"differ: {path} {extra}"; differ := differ + 1
  IO.println $ if differ == 0 then "dumps: identical" else s!"dumps: {differ} differ"
  return if differ == 0 then 0 else 1

/-! ## `shrink` -/

structure ShrinkArgs where
  words : Array String := #[]
  slower : Option Nat := none
  minDiff : Nat := 0
  model : Bool := false
  bytes : Bool := false
  out : Option String := none

def shrinkCmd : Cli.Command ShrinkArgs where
  name := "c17bench shrink"
  summary := "the smallest part of a file on which a failure remains, by delta debugging"
  model := "\
The failure, on an input:
  with one BIN: BIN --dump and BIN --dump --model print different outputs;
  with two BINs: the two BINs' --dump differ, in the mode that --model picks;
  with two BINs and --slower PCT: the second BIN executes at least PCT percent more
  instructions than the first, in the mode that --model picks, each count without the BIN's
  count on an empty file (its startup); counted by callgrind, which needs `valgrind`.
Dumps are compared as `c17bench dump` compares them. Each test is deterministic.

FILE must fail. Its lines are then removed by delta debugging (ddmin): halves, quarters and so on,
then each piece's complement, keeping every removal after which the input still fails, until no
single line can be removed; with --bytes, the same follows on the bytes of what is left. Each
smaller failing input is reported as it is found, with its size. The result is written to --out,
FILE.shrunk by default, and printed if it is shorter than 1000 bytes.

Exit status 0 when FILE failed and the result is written, 1 when FILE does not fail."
  init := {}
  opts := [
    .nat "slower" "PCT" "the failure is a slowdown of at least PCT percent"
      ({ · with slower := some · }),
    .nat "min-diff" "N" "with --slower, also require at least N extra instructions (0)"
      ({ · with minDiff := · }),
    .flag "model" "test the --model mode instead of the fast path" ({ · with model := true }),
    .flag "bytes" "after the lines, remove single bytes" ({ · with bytes := true }),
    .text "out" "FILE" "where to write the result (FILE.shrunk)" ({ · with out := some · })]
  args := { value := "BIN", usage? := some "BIN [BIN] FILE", min := 2, max := some 3,
            help := "one or two c17scan builds, then the FILE that fails",
            add := fun a w => .ok { a with words := a.words.push w } }
  check a :=
    if a.slower.isSome && a.words.size != 3 then .error "--slower compares two BINs"
    else if a.minDiff > 0 && a.slower.isNone then .error "--min-diff requires --slower"
    else .ok a

/-- Whether `input`, written to `path`, fails as `a` says; `startup` holds the BINs' counts on an
empty file, for `--slower`. -/
def shrinkFails (a : ShrinkArgs) (bins : Array String) (startup : Array Nat) (path : String)
    (input : ByteArray) : IO Bool := do
  IO.FS.writeBinFile path input
  let mode := if a.model then #["--model"] else #[]
  match a.slower, bins with
  | some pct, #[x, y] =>
    let cx := (← instructions x (mode.push path)) - startup[0]?.getD 0
    let cy := (← instructions y (mode.push path)) - startup[1]?.getD 0
    return cy * 100 ≥ cx * (100 + pct) && cy ≥ cx + a.minDiff
  | _, #[x] => return (← dump x #[path]) != (← dump x #["--model", path])
  | _, #[x, y] => return (← dump x (mode.push path)) != (← dump y (mode.push path))
  | _, _ => return false

def shrink (a : ShrinkArgs) : IO UInt32 := do
  let some file := a.words.back? | return 2
  let bins := a.words.pop
  let original ← IO.FS.readBinFile file
  IO.FS.withTempFile fun _ path => do
    let startup ← if a.slower.isSome then
        IO.FS.withTempFile fun _ empty => bins.mapM fun b => instructions b #[empty.toString]
      else pure #[]
    let fails ← memoizeBytes $ shrinkFails a bins startup path.toString
    unless ← fails original do
      IO.eprintln s!"c17bench shrink: {file} does not fail"
      return 1
    IO.println s!"{file}: {original.size} bytes, {(lines original).size} lines, fails"
    let best ← ddmin (fun ls => do
      let bs := joinBytes ls
      let ok ← fails bs
      if ok then IO.println s!"  {bs.size} bytes, {ls.size} lines"
      return ok) (lines original)
    let toks ← ddmin (fun ts => do
      let bs := joinBytes ts
      let ok ← fails bs
      if ok then IO.println s!"  {bs.size} bytes, {ts.size} chunks"
      return ok) (tokenChunks $ joinBytes best)
    let mut result := joinBytes toks
    if a.bytes then
      let bs ← ddmin (fun bs => do
        let ok ← fails ⟨bs⟩
        if ok then IO.println s!"  {bs.size} bytes"
        return ok) result.data
      result := ⟨bs⟩
    let out := a.out.getD s!"{file}.shrunk"
    writeBinFileAtomic out result
    IO.println s!"{out}: {result.size} bytes"
    if result.size < 1000 then
      IO.println $ (String.fromUTF8? result).getD "(not UTF-8)"
    return 0

/-! ## `ir` -/

structure IrArgs where
  dirs : Array String := #[]
  top : Nat := 12
  check : Bool := false
  only : String := ""

def irCmd : Cli.Command IrArgs where
  name := "c17bench ir"
  summary := "the C that Lean emits, by declaration: size, allocations, closure and generic calls"
  model := "\
DIR is a Lake ir directory, as .lake/build/ir. The package symbol prefix (as lp_kip_) is extracted
programmatically from DIR/Bench/Ir.c when present (falling back to lp_kip_ / lp_c17_). Every
matching C function is read and named by its Lean declaration. For each, the report counts:
  lines;
  allocations: lean_alloc_ctor, lean_alloc_closure, and boxed USize, UInt64 and Float;
  closure calls: lean_apply_N, a call through a function pointer;
  generic calls: calls of a function that the compiler lifted out of a lexer (_elam_) and did not
  specialize (no _at_ in its name), which take the stream's instance as a record of functions.
These are counts of sites in the code, not of executions.

Printed: a line per module, then the --top N functions (12 by default) by lines. With a second
DIR, both builds side by side, and the functions whose size changed most. --only TEXT keeps the
modules whose path contains TEXT. With --check, the specialized functions (_at_ or spec_ in their
names) that make generic calls are listed, from the last DIR, and the exit status is 1 if there is
one, else 0: a specialized copy that calls generic code is the regression to catch, while a
module's own generic definitions are not run by the executable. --check also compiles each module
that folds over blocks of bytes (`ByteArray.foldBlock`) again, and fails if the C compiler does not
report the loop as vectorized: nothing in Lean can ask for that."
  init := {}
  opts := [
    .nat "top" "N" "how many functions to list (12)" ({ · with top := · }),
    .text "only" "TEXT" "only modules whose path contains TEXT" ({ · with only := · }),
    .flag "check" "fail if a specialized function makes a generic call, or a fold over bytes is not vectorized"
      ({ · with check := true })]
  args := { value := "DIR", min := 1, max := some 2,
            help := "a Lake ir directory; a second one to compare with the first",
            add := fun a d => .ok { a with dirs := a.dirs.push d } }

/-- The totals of `fs` for one module. -/
def irTotals (fs : Array CFun) : Nat × Nat × Nat × Nat × Nat :=
  fs.foldl (init := (0, 0, 0, 0, 0)) fun (n, l, a, c, g) f =>
    (n + 1, l + f.lines, a + f.allocs, c + f.closureCalls, g + f.generic)

def irModules (fs : Array CFun) : Array String :=
  fs.foldl (init := #[]) fun ms f => if ms.contains f.module then ms else ms.push f.module

def ir (a : IrArgs) : IO UInt32 := do
  let keep (fs : Array CFun) :=
    fs.filter fun f => a.only.isEmpty || (f.module.splitOn a.only).length > 1
  let builds ← a.dirs.mapM fun d => return keep (← irFunctions ⟨d⟩)
  let mods := irModules $ builds.foldl (· ++ ·) #[]
  let rows := mods.map fun m => (m, builds.map fun fs => irTotals $ fs.filter (·.module == m))
  let lastLines (ts : Array (Nat × Nat × Nat × Nat × Nat)) := (ts.back?.map (·.2.1)).getD 0
  let rows := rows.qsort fun x y => lastLines x.2 > lastLines y.2
  IO.println s!"{padRight "module" 42} fns   lines  allocs closures generic"
  for (m, ts) in rows do
    for (t, k) in ts.zipIdx do
      let (n, l, al, c, g) := t
      let tag := if ts.size > 1 then s!" [{k + 1}]" else ""
      IO.println s!"{padRight (m ++ tag) 40}{n}\t{l}\t{al}\t{c}\t{g}"
  let fs := builds.back?.getD #[]
  if builds.size == 1 then
    IO.println s!"\nlargest {a.top} functions: lines, allocations, closure calls, generic calls"
    for f in (fs.qsort (·.lines > ·.lines)).extract 0 a.top do
      IO.println s!"  {f.lines}\t{f.allocs}\t{f.closureCalls}\t{f.generic}\t{f.name}  ({f.module})"
  else
    let old := builds[0]?.getD #[]
    let size (xs : Array CFun) (n : String) := (xs.filter (·.name == n)).foldl (· + ·.lines) 0
    let names := irModules $ (old ++ fs).map fun f => { f with module := f.name }
    let deltas := names.map fun n => (n, size old n, size fs n)
    let diff (x y : Nat) := max (x - y) (y - x)
    let moved := (deltas.filter fun (_, x, y) => x != y).qsort fun (_, x, y) (_, u, v) =>
      diff x y > diff u v
    IO.println s!"\n{moved.size} functions changed size; the {a.top} that changed most (lines):"
    for (n, x, y) in moved.extract 0 a.top do
      IO.println s!"  {x} -> {y}\t{n}"
  if a.check then
    let specialized (f : CFun) :=
      (f.name.splitOn "_at_").length > 1 || (f.name.splitOn "spec_").length > 1
    let bad := fs.filter fun f => specialized f && f.generic > 0
    for f in bad do IO.println s!"generic calls: {f.generic} in {f.name} ({f.module})"
    let folds := fs.filter fun f => specialized f && f.loops && (f.name.splitOn "foldBlock").length > 1
    let dir := a.dirs.back?.getD ""
    let scalar ← folds.filterM fun f => do
      let lines ← vectorizedLines s!"{dir}/{f.module}.c"
      return !lines.any fun n => f.line ≤ n && n < f.line + f.lines
    for f in scalar do IO.println s!"not vectorized: {f.name} ({f.module})"
    unless bad.isEmpty && scalar.isEmpty do return 1
    IO.println s!"check: no generic calls, {folds.size} folds over bytes vectorized"
  return 0

/-! ## `reads` -/

structure ReadsArgs where
  corpus : Corpus := {}
  top : Nat := 5

def readsCmd : Cli.Command ReadsArgs where
  name := "c17bench reads"
  summary := "how often each layer is asked for a character, by the verified lexers, per case"
  model := corpusModel ++ "\n\n\
Each case is scanned in this process as `c17scan` scans it, by the verified lexers (no fast
path), over phases 1 and 2 with a counter under each layer (`Bench.Counted`). The line of a case:
its characters after phase 2 and its lexemes; the reads asked of the splice layer by the lexers
(lexers) and by the scan loop besides (loop), the reads the splice layer asked of the trigraph
layer (splices), and those the trigraph layer asked of the cursor, each a UTF-8 decode (decodes),
each as a multiple of what reading the file through once asks of that layer, so that 1.00 is
every character read once; and the kind of lexeme with the largest share of the lexers' reads
beyond the characters, with that share. Then the --top N lexemes (5 by
default) of all cases with the most reads beyond their length. These are counts of calls, the
same on every run."
  init := {}
  opts := corpusOpts (·.corpus) ({ · with corpus := · }) ++
    [.nat "top" "N" "how many lexemes to list (5)" ({ · with top := · })]

/-- `n / d` with two decimals. -/
def ratio (n d : Nat) : String := if d == 0 then "-" else decimal ((n * 100 + d / 2) / d) 2

def readsRun (a : ReadsArgs) : IO UInt32 := do
  IO.println s!"{padRight "case" 22}    chars  lexemes  lexers  loop splices decodes  \
    excess mostly in"
  let mut worst : Array (Nat × Nat × Nat × String × String) := #[]
  for path in ← a.corpus.files do
    let name := path.fileName.getD ""
    match ← reads (← IO.FS.readBinFile path) a.top with
    | .error e => IO.println s!"{padRight name 22} {e}"
    | .ok r =>
      let kindAt (i : Nat) := r.kinds[i]?.getD (0, 0, 0)
      let excess (k : Nat × Nat × Nat) := k.2.2 - k.2.1
      let lexers := r.kinds.foldl (· + ·.2.2) 0
      let lexemes := r.kinds.foldl (· + ·.1) 0 - (kindAt 0).1 - (kindAt 6).1
      let k := (List.range 7).foldl (init := 0) fun b i =>
        if excess (kindAt i) > excess (kindAt b) then i else b
      let all := lexers - r.chars
      let o0 := r.once[0]?.getD 0
      let o1 := r.once[1]?.getD 0
      let o2 := r.once[2]?.getD 0
      IO.println s!"{padRight name 22} {padLeft (toString r.chars) 8} \
        {padLeft (toString lexemes) 8}  {padLeft (ratio lexers o2) 6} \
        {padLeft (ratio (r.driver[2]?.getD 0) o2) 5}  {padLeft (ratio (r.total[1]?.getD 0) o1) 6}  \
        {padLeft (ratio (r.total[0]?.getD 0) o0) 6}  {kindNames[k]?.getD "?"} \
        {ratio (excess (kindAt k) * 100) all}%"
      let named := r.worst.map fun ((e, x, l, t) : Nat × Nat × Nat × String) =>
        (e, x, l, t, name)
      worst := (worst ++ named).qsort (·.1 > ·.1)
      worst := worst.extract 0 a.top
  IO.println s!"\nread most beyond their length: excess, reads, length, case, spelling"
  for (e, x, l, t, n) in worst do
    IO.println s!"  {e}\t{x}\t{l}\t{n}\t{t.quote}"
  return 0

/-! ## `elab` -/

structure ElabArgs where
  files : Array String := #[]
  min : Nat := 10
  top : Nat := 20
  only : String := ""

def elabCmd : Cli.Command ElabArgs where
  name := "c17bench elab"
  summary := "where elaboration goes: files, declarations and steps, from Lean's profiler trace"
  model := "\
Each FILE (by default, every file of the library C17) is elaborated again, one at a time, by
`lean --json -Dtrace.profiler=true -DElab.async=false`, with the threshold --min MS (10 by
default): Lean reports each command as a tree of the steps, kernel checks and compilations in it
that took at least MS, with their times. The imports must be built (`lake build`).

Printed, the --top N (20 by default) of each:
  files, by the time of their commands over the threshold, and their kernel time;
  declarations: the time of the command, its kernel time, where it starts and what it declares;
  steps, by their own time: a step's time less that of the steps, kernel checks and compilations
  in it. A step is a tactic, a term against its expected type, a kernel check (Kernel), a
  compilation (Compiler) or a definition's processing (Elab.def.processPreDef). Its line is the
  first of its command's that starts as its text does, or its command's, marked ~, if none does.
Last, the steps elaborated more than once at the same place, by their total own time: the
right-hand side of `|`-joined patterns is elaborated once for each, as are the tactics after
`<;>` or in `all_goals`. With --only TEXT, only the steps whose class or text contains TEXT (as
`simp`, or `Kernel`).
Times are measured: they change by a few percent from run to run, and the trace adds to them."
  init := {}
  opts := [
    .nat "min" "MS" "the profiler's threshold, in milliseconds (10)" ({ · with min := · }),
    .nat "top" "N" "how many of each to list (20)" ({ · with top := · }),
    .text "only" "TEXT" "only steps whose class or text contains TEXT" ({ · with only := · })]
  args := { value := "FILE", help := "a Lean file of the project; by default every file of C17",
            add := fun a f => .ok { a with files := a.files.push f } }

/-- `x` milliseconds, as a whole number. -/
def showMs (x : Float) : String := toString x.round.toUInt64

def elabRun (a : ElabArgs) : IO UInt32 := do
  let files ← if !a.files.isEmpty then pure a.files else do
    let all ← System.FilePath.walkDir "C17"
    pure $ (all.filter fun f => f.extension == some "lean" &&
      !f.toString.startsWith "C17/Example").map (·.toString) |>.qsort (· < ·)
  let env ← IO.Process.output { cmd := "lake", args := #["env", "printenv", "LEAN_PATH"] }
  if env.exitCode != 0 then
    throw $ .userError s!"`lake env` failed ({env.exitCode}), is lake on the PATH? {env.stderr}"
  let leanPath := env.stdout.trimAscii.toString
  let mut decls : Array Elab.Decl := #[]
  let mut steps : Array Elab.Step := #[]
  let mut errors : Array String := #[]
  for f in files do
    let args := #["--json", "-Dtrace.profiler=true", s!"-Dtrace.profiler.threshold={a.min}",
      "-DElab.async=false", f]
    let out ← IO.Process.output { cmd := "lean", env := #[("LEAN_PATH", some leanPath)], args }
    let (ds, ss, es) := Elab.read f (← IO.FS.readFile f) out.stdout
    decls := decls ++ ds; steps := steps ++ ss; errors := errors ++ es
    if out.exitCode != 0 && es.isEmpty then
      errors := errors.push s!"{f}: lean exited with {out.exitCode} {out.stderr.take 200}"
  for e in errors.extract 0 5 do IO.eprintln e
  let byFile := files.map fun f =>
    let ds := decls.filter (·.file == f)
    (f, ds.foldl (· + ·.ms) 0, ds.foldl (· + ·.kernel) 0)
  let total := byFile.foldl (· + ·.2.1) 0
  IO.println s!"{files.size} files, {showMs total} ms in commands over {a.min} ms\n"
  IO.println "    ms  kernel  file"
  for (f, t, k) in (byFile.qsort (·.2.1 > ·.2.1)).extract 0 a.top do
    IO.println s!"{padLeft (showMs t) 6}  {padLeft (showMs k) 6}  {f}"
  IO.println "\n    ms  kernel  declaration"
  for d in (decls.qsort (·.ms > ·.ms)).extract 0 a.top do
    IO.println s!"{padLeft (showMs d.ms) 6}  {padLeft (showMs d.kernel) 6}  \
      {d.file}:{d.line}  {d.decl}"
  let keep := steps.filter fun s =>
    a.only.isEmpty || ((s.cls ++ " " ++ s.text).splitOn a.only).length > 1
  IO.println s!"\n   own      ms  step{if a.only.isEmpty then "" else s!" ({a.only})"}"
  for s in (keep.qsort (·.own > ·.own)).extract 0 a.top do
    let cls := if s.cls == "Elab.step" then "" else s!"[{s.cls}] "
    IO.println s!"{padLeft (showMs s.own) 6}  {padLeft (showMs s.ms) 6}  \
      {s.file}:{s.line}{if s.found then "" else "~"}  {s.decl}: {cls}{s.text}"
  -- the same step at the same place, more than once: an alternative's right-hand side shared by
  -- `|`-joined patterns, `<;>`, `all_goals`, a macro
  let key (s : Elab.Step) := s!"{s.file}:{s.line}  {s.decl}: {s.text}"
  let mut groups : Std.HashMap String (Nat × Float) := {}
  for s in keep do
    if s.cls == "Elab.step" && s.found then
      groups := groups.alter (key s) fun o => let (n, t) := o.getD (0, 0); some (n + 1, t + s.own)
  let rep := (groups.toArray.filter (·.2.1 > 1)).qsort (·.2.2 > ·.2.2)
  IO.println s!"\n  own   times  step elaborated more than once at one place"
  for (k, n, t) in rep.extract 0 a.top do
    IO.println s!"{padLeft (showMs t) 6}  {padLeft (toString n) 6}  {k}"
  return if errors.isEmpty then 0 else 1

/-! ## `build` -/

structure BuildArgs where
  clean : Bool := false

def buildCmd : Cli.Command BuildArgs where
  name := "c17bench build"
  summary := "time `lake build` of this directory, with its critical path"
  model := "\
Runs `lake build` in the current directory (after `lake clean` with --clean) and prints: its wall
time; the number of jobs; the time of all Lean jobs and of all C compilations, from Lake's times
per job; the critical path, the longest chain of jobs in which each module comes after its
imports and its C after the module, the least time the build can take with every core free; and
the ten slowest jobs. `lake clean` removes c17bench too, so --clean builds it again afterwards, if
this directory has it. An error of `lake` is an error of the command."
  init := {}
  opts := [.flag "clean" "run `lake clean` first, for a build from nothing"
    ({ · with clean := true })]

/-- Run `lake` with `args`, failing with its output if it fails. -/
def lake (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "lake", args }
  unless out.exitCode == 0 do
    throw $ IO.userError s!"lake {" ".intercalate args.toList} failed ({out.exitCode}):\n\
      {out.stdout}{out.stderr}"
  return out.stdout

def build (a : BuildArgs) : IO UInt32 := do
  if a.clean then discard $ lake #["clean"]
  let t₀ ← IO.monoNanosNow
  let stdout ← lake #["build"]
  let wallMs := ((← IO.monoNanosNow) - t₀) / 1000000
  let jobs := (stdout.splitOn "\n").toArray.filterMap parseBuilt
  let lean := jobs.foldl (fun n (j, t) => if j.contains ':' then n else n + t) 0
  let c := jobs.foldl (fun n (j, t) => if j.endsWith ":c.o" then n + t else n) 0
  let (path, chain) ← criticalPath jobs
  IO.println s!"wall {decimal wallMs 3} s; jobs {jobs.size}; Lean {decimal lean 3} s; C {decimal c 3} s; \
    critical path {decimal path 3} s"
  IO.println s!"  {" → ".intercalate chain}"
  let top := (jobs.qsort fun a b => a.2 > b.2).toList.take 10
  IO.println s!"  slowest: {", ".intercalate $ top.map fun (j, t) => s!"{j} {decimal t 3}"}"
  if a.clean then discard $ IO.Process.output { cmd := "lake", args := #["build", "c17bench"] }
  return 0

/-! ## `fuzz` -/

structure FuzzArgs where
  corpus : Corpus := {}
  iters : Nat := 5000
  seed : Nat := 1
  maxSize : Nat := 4096
  out : String := ".lake/bench/fuzz-crash"
  saveCorpus : Option String := none

def fuzzCmd : Cli.Command FuzzArgs where
  name := "c17bench fuzz"
  summary := "coverage-guided differential fuzzer (fast path vs --model)"
  model := "\
Mutates a seed corpus using the specification dictionaries, line splices, trigraphs, and UTF-8
fragments, tracking newly covered `(route, kind)` pairs via `Bench.Profile`. For each candidate,
compares what the fast path reads and counts against `Phase2.model`; on divergence, automatically
shrinks the counterexample with `ddmin` and writes it to --out."
  init := {}
  opts := corpusOpts (·.corpus) ({ · with corpus := · }) ++ [
    .nat "iters" "N" "number of fuzzing iterations (5000)" ({ · with iters := · }),
    .nat "seed" "N" "PRNG seed (1)" ({ · with seed := · }),
    .nat "max-size" "BYTES" "maximum mutated input size (4096)" ({ · with maxSize := · }),
    .text "out" "FILE" "where to write a shrunk divergence (.lake/bench/fuzz-crash)"
      ({ · with out := · }),
    .text "save-corpus" "DIR" "optional directory to save newly-covering inputs"
      ({ · with saveCorpus := some · })]

/-- Record any newly hit `(route, kind)` pairs from `pr` into `covered`, returning the updated
bitmap, total count, and whether at least one new pair was covered. -/
def markCovered (covered : Array Bool) (covCount : Nat) (pr : Profile) : Array Bool × Nat × Bool :=
  (List.range covered.size).foldl (init := (covered, covCount, false)) fun (cov, cnt, novel) i =>
    if pr.pairs[i]?.getD 0 > 0 && !(cov[i]?.getD false) then
      (cov.setIfInBounds i true, cnt + 1, true)
    else (cov, cnt, novel)

def fuzzRun (a : FuzzArgs) : IO UInt32 := do
  let mut queue : Array ByteArray := #[]
  if ← System.FilePath.pathExists a.corpus.dir then
    for path in ← a.corpus.files do
      let bs ← IO.FS.readBinFile path
      queue := queue.push $ if bs.size > a.maxSize then bs.extract 0 a.maxSize else bs
  if queue.isEmpty then
    for f in families do
      queue := queue.push $ generate f (min 256 a.maxSize)
  if let some dir := a.saveCorpus then
    IO.FS.createDirAll dir
  let totalPairs := Route.all.size * 5
  let mut covered : Array Bool := .replicate totalPairs false
  let mut covCount := 0
  let mut rng : Rng := ⟨a.seed.toUInt64 + 1⟩
  for bs in queue do
    if let .ok pr := profile bs then
      let (cov', cnt', _) := markCovered covered covCount pr
      covered := cov'; covCount := cnt'
  for iter in [0:a.iters] do
    let (idx, st) := (below queue.size).run ⟨rng, ""⟩
    let (cand, st) := (Fuzz.mutate queue (queue[idx]?.getD .empty) a.maxSize).run st
    rng := st.rng
    if Fuzz.diverges cand then
      IO.println s!"DIVERGENCE at iter {iter} ({cand.size} bytes), shrinking..."
      let shrunk ← Fuzz.shrinkDivergence cand
      if let some parent := (System.FilePath.mk a.out).parent then
        IO.FS.createDirAll parent
      writeBinFileAtomic a.out shrunk
      IO.println s!"wrote shrunk counterexample ({shrunk.size} bytes) to {a.out}"
      if shrunk.size < 1000 then
        IO.println $ (String.fromUTF8? shrunk).getD "(not UTF-8)"
      return 1
    if let .ok pr := profile cand then
      let (cov', cnt', novel) := markCovered covered covCount pr
      covered := cov'; covCount := cnt'
      if novel then
        queue := queue.push cand
        if let some dir := a.saveCorpus then
          IO.FS.writeBinFile (System.FilePath.mk dir / s!"cov_{queue.size}") cand
  IO.println s!"fuzz: {a.iters} iters, 0 divergences, {covCount}/{totalPairs} (route,kind) pairs, \
    corpus {queue.size}"
  return 0

end Bench
