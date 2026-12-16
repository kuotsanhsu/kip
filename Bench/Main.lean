import Bench.Gen
import Bench.Profile
import Bench.Run

/-! # `c17bench`: benchmarks for `c17scan`

```text
lake exe c17bench gen     [--size BYTES] [--dir DIR]   write the cases (`list` names them)
lake exe c17bench profile [--check] [--dir DIR]        which branch reads each lexeme, per case
lake exe c17bench instr   BIN... [--dir DIR]           instructions, fast path and --model
lake exe c17bench wall    BIN... [--runs N] [--dir DIR]   wall time, interleaved runs
lake exe c17bench dump    BIN BIN [--dir DIR]          compare `--dump` output, both modes
lake exe c17bench build   [--clean]                    time `lake build` (after `lake clean`)
```

The cases go to `.lake/bench/cases` unless `--dir` says otherwise; any other file put there (say,
SQLite's amalgamation) is measured with them. `--only TEXT` keeps the cases whose name has `TEXT`.
In tables, the last build is compared with the first. -/

open Bench

/-- What each family is for: the routes that must read at least the given share of its lexemes
(of its white-space runs, for `space`). -/
def expectations : List (String × List Route × Nat) :=
  [("fast_ident", [.ident], 95), ("fast_number", [.number], 95), ("fast_string", [.string], 95),
   ("fast_char", [.char], 95), ("fast_solo", [.solo], 99), ("fast_punct", [.punct1, .punct2], 95),
   ("fast_trie", [.punctTrie], 95), ("fast_line_comment", [.lineComment], 95),
   ("fast_block_comment", [.blockComment], 95), ("fast_space", [.space], 95),
   ("bail_ident_q", [.identModel], 45), ("bail_ident_utf8", [.identModel], 45),
   ("bail_number_sign", [.numberModel], 95), ("bail_string_escape", [.stringModel], 95),
   ("bail_comment_utf8", [.blockCommentModel], 95), ("bail_dot", [.dotModel], 40),
   ("model_trigraph", [.modelQuestion], 85), ("model_question", [.modelQuestion], 80),
   ("model_splice", [.identModel], 90), ("model_splice_chain", [.modelBackslash], 90),
   ("model_ucn", [.identModel], 90), ("model_escape", [.stringModel], 90),
   ("model_header", [.modelHeader], 30), ("model_prefix", [.identModel], 60),
   ("model_digraph", [.ltModel, .punctTrie], 40), ("edge_long_ident", [.ident], 99),
   ("edge_partial_comment", [.blockCommentModel], 99),
   ("edge_quotes", [.charModel, .stringModel, .modelBackslash], 90),
   ("edge_undefined", [.charModel, .stringModel], 99), ("edge_control", [.modelOther], 95),
   ("utf8_1", [.ident], 95), ("utf8_2", [.modelNonAscii], 95), ("utf8_3", [.modelNonAscii], 95),
   ("utf8_4", [.modelNonAscii], 95)]

structure Options where
  dir : System.FilePath := ".lake/bench/cases"
  size : Nat := 1 <<< 20
  runs : Nat := 11
  only : String := ""
  check : Bool := false
  clean : Bool := false
  bins : Array String := #[]

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--dir" :: d :: r, o => parseArgs r { o with dir := d }
  | "--size" :: n :: r, o => match n.toNat? with
    | some n => parseArgs r { o with size := n } | none => .error s!"--size {n}"
  | "--runs" :: n :: r, o => match n.toNat? with
    | some n => parseArgs r { o with runs := n } | none => .error s!"--runs {n}"
  | "--only" :: t :: r, o => parseArgs r { o with only := t }
  | "--check" :: r, o => parseArgs r { o with check := true }
  | "--clean" :: r, o => parseArgs r { o with clean := true }
  | a :: r, o => if a.startsWith "--" then .error s!"unknown option {a}"
    else parseArgs r { o with bins := o.bins.push a }

/-- The files of the corpus, by name. -/
def corpus (o : Options) : IO (Array System.FilePath) := do
  let entries ← o.dir.readDir
  let files := entries.filter (·.fileName.contains o.only) |>.map (·.path)
  return files.qsort (·.toString < ·.toString)

def label (bin : String) : String :=
  let parts := (bin.splitOn "/").filter (· ≠ "")
  -- `…/NAME/.lake/build/bin/c17scan` is labeled `NAME`.
  if parts.length ≥ 5 then parts[parts.length - 5]! else bin

def gen (o : Options) : IO Unit := do
  IO.FS.createDirAll o.dir
  let t₀ ← IO.monoNanosNow
  let mut total := 0
  let mut cases := 0
  for f in families do
    if f.name.contains o.only then
      let bytes := generate f o.size
      IO.FS.writeBinFile (o.dir / f.name) bytes
      total := total + bytes.size
      cases := cases + 1
  let ms := ((← IO.monoNanosNow) - t₀) / 1000000
  IO.println s!"{cases} cases, {commas total} bytes in {o.dir}, {ms} ms"

def profileCmd (o : Options) : IO UInt32 := do
  let mut failed := 0
  IO.println s!"{padRight "case" 22} lexemes  fast%  top routes (share of lexemes, of bytes)"
  for path in ← corpus o do
    let name := path.fileName.getD ""
    match profile (← IO.FS.readBinFile path) with
    | .error e =>
      let ok := name == "edge_bad_utf8"
      IO.println s!"{padRight name 22} {e}{if ok then "" else "  FAIL"}"
      unless ok do failed := failed + 1
    | .ok pr =>
      let lex := pr.lexemes.foldl (· + ·) 0
      let fast := Route.all.foldl (fun n r => if r.fast then n + pr.lexemes[r.index]! else n) 0
      let bytes := pr.bytes.foldl (· + ·) 0
      let share (n total : Nat) := n * 100 / max total 1
      let top := (Route.all.qsort fun r s => pr.lexemes[r.index]! > pr.lexemes[s.index]!).toList
      let tops := (top.take 4).filter (pr.lexemes[·.index]! > 0) |>.map fun r =>
        s!"{r.name} {share pr.lexemes[r.index]! lex}%/{share pr.bytes[r.index]! bytes}%"
      let verdict ← match expectations.find? (·.1 == name) with
        | some (_, rs, want) =>
          let got := pr.percent rs
          if got ≥ want then pure s!"  ok {rs.map Route.name} {got}% ≥ {want}%"
          else do failed := failed + 1; pure s!"  FAIL {rs.map Route.name} {got}% < {want}%"
        | none => pure ""
      let fastShare := padLeft (toString (share fast lex)) 4
      IO.println s!"{padRight name 22} {padLeft (commas lex) 9} {fastShare}%  \
        {", ".intercalate tops}{if o.check then verdict else ""}"
  return if o.check && failed > 0 then 1 else 0

def instr (o : Options) : IO Unit := do
  let heads := o.bins.toList.map fun b => padLeft (label b) 15
  IO.println s!"{padRight "case" 22} mode  {" ".intercalate heads}    change"
  let mut logs : Array (Array Float) := #[#[], #[]]
  for path in ← corpus o do
    for (mode, extra, k) in [("fast", #[], 0), ("model", #["--model"], 1)] do
      let mut counts := #[]
      for b in o.bins do counts := counts.push (← instructions b (extra.push path.toString))
      let r := counts.back!.toFloat / counts[0]!.toFloat
      logs := logs.modify k (·.push r.log)
      IO.println s!"{padRight (path.fileName.getD "") 22} {padRight mode 5} \
        {" ".intercalate (counts.toList.map fun c => padLeft (commas c) 15)}  \
        {padLeft (signedPercent r) 7}"
  for (mode, k) in [("fast", 0), ("model", 1)] do
    let ls := logs[k]!
    if ls.size > 0 then
      let mean := Float.exp (ls.foldl (· + ·) 0 / ls.size.toFloat)
      IO.println s!"geometric mean, {mode}: {signedPercent mean}"

def wall (o : Options) : IO Unit := do
  for path in ← corpus o do
    for (mode, extra) in [("fast", #[]), ("model", #["--model"])] do
      let mut times : Array (Array Nat) := .replicate o.bins.size #[]
      for _ in [0:o.runs] do
        for i in [0:o.bins.size] do
          times := times.modify i (·.push (← wallTime o.bins[i]! (extra.push path.toString)))
      let cells := times.toList.map fun ts =>
        let ts := ts.qsort (· < ·)
        s!"{padLeft (milli (ts[0]! / 1000)) 8} {padLeft (milli (ts[ts.size / 2]! / 1000)) 8} ms"
      IO.println s!"{padRight (path.fileName.getD "") 22} {padRight mode 5} min/median \
        {" | ".intercalate cells}"

def dumpCmd (o : Options) : IO UInt32 := do
  let #[a, b] := o.bins | throw (IO.userError "dump: give two builds")
  let mut differ := 0
  for path in ← corpus o do
    for extra in [#[], #["--model"]] do
      let args := extra.push path.toString
      if (← dump a args) != (← dump b args) then
        IO.println s!"differ: {path} {extra}"; differ := differ + 1
  IO.println (if differ == 0 then "dumps: identical" else s!"dumps: {differ} differ")
  return if differ == 0 then 0 else 1

/-- Run `lake` with `args`, failing with its output if it fails. -/
def lake (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "lake", args }
  unless out.exitCode == 0 do
    throw (IO.userError s!"lake {" ".intercalate args.toList} failed ({out.exitCode}):\n\
      {out.stdout}{out.stderr}")
  return out.stdout

def build (o : Options) : IO Unit := do
  if o.clean then discard <| lake #["clean"]
  let t₀ ← IO.monoNanosNow
  let stdout ← lake #["build"]
  let wallMs := ((← IO.monoNanosNow) - t₀) / 1000000
  let jobs := (stdout.splitOn "\n").toArray.filterMap parseBuilt
  let lean := jobs.foldl (fun n (j, t) => if j.contains ':' then n else n + t) 0
  let c := jobs.foldl (fun n (j, t) => if j.endsWith ":c.o" then n + t else n) 0
  let (path, chain) ← criticalPath jobs
  IO.println s!"wall {milli wallMs} s; jobs {jobs.size}; Lean {milli lean} s; C {milli c} s; \
    critical path {milli path} s"
  IO.println s!"  {" → ".intercalate chain}"
  let top := (jobs.qsort fun a b => a.2 > b.2).toList.take 10
  IO.println s!"  slowest: {", ".intercalate (top.map fun (j, t) => s!"{j} {milli t}")}"
  -- `lake clean` removed this program too; a tree without it (an older commit) just stays clean.
  if o.clean then discard <| IO.Process.output { cmd := "lake", args := #["build", "c17bench"] }

def main (args : List String) : IO UInt32 := try
  let usage := "usage: c17bench (gen | list | profile | instr | wall | dump | build) [options]"
  match args with
  | cmd :: rest =>
    match parseArgs rest {} with
    | .error e => IO.eprintln s!"c17bench: {e}\n{usage}"; return 2
    | .ok o =>
      match cmd with
      | "gen" => gen o; return 0
      | "list" => for f in families do IO.println s!"{padRight f.name 22} {f.doc}"
                  return 0
      | "profile" => profileCmd o
      | "instr" => instr o; return 0
      | "wall" => wall o; return 0
      | "dump" => dumpCmd o
      | "build" => build o; return 0
      | _ => IO.eprintln usage; return 2
  | [] => IO.eprintln usage; return 2
catch e =>
  IO.eprintln s!"c17bench: {e}"
  return 1
