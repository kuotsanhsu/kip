import Std.Data.HashMap

/-! # Running `c17scan` builds and `lake`

Instruction counts come from callgrind, which is deterministic: the check for a change that should
not slow anything down. Wall times are the minimum and median of interleaved runs. Builds are timed
from Lake's own per-job times. -/

namespace Bench

/-- `n` with a comma every three digits. -/
def commas (n : Nat) : String :=
  let s := toString n
  let rec go (cs : List Char) (k : Nat) : List Char :=
    match cs with
    | [] => []
    | c :: cs => if k > 0 && k % 3 == 0 then c :: ',' :: go cs (k - 1) else c :: go cs (k - 1)
  String.ofList $ go s.toList (s.length - 1)

def padLeft (s : String) (n : Nat) : String := "".pushn ' ' (n - s.length) ++ s
def padRight (s : String) (n : Nat) : String := s ++ "".pushn ' ' (n - s.length)

/-- `x` thousandths, as a decimal. -/
def milli (x : Nat) : String :=
  let f := toString (x % 1000)
  s!"{x / 1000}.{"".pushn '0' (3 - f.length)}{f}"

/-- The change from 1 to `r`, as a signed percentage with two decimals. -/
def signedPercent (r : Float) : String :=
  let x := (r - 1) * 10000
  let n := (if x < 0 then x - 0.5 else x + 0.5).toInt64.toInt
  let frac := toString (n.natAbs % 100)
  s!"{if n < 0 then "-" else "+"}{n.natAbs / 100}.{"".pushn '0' (2 - frac.length)}{frac}%"

/-- The instructions a run of `bin` executes, counted by callgrind. -/
def instructions (bin : String) (args : Array String) : IO Nat := do
  let callgrind := #["--tool=callgrind", "--callgrind-out-file=/dev/null"]
  let out ← IO.Process.output { cmd := "valgrind", args := callgrind ++ #[bin] ++ args }
  let some line := (out.stderr.splitOn "\n").find? (·.contains "Collected")
    | throw $ IO.userError s!"valgrind: no count for {bin} {args}\n{out.stderr}"
  let some n := (line.splitOn ":").getLast? >>= fun s => s.trimAscii.toString.toNat?
    | throw $ IO.userError s!"valgrind: cannot read {line}"
  return n

/-- Nanoseconds for one run of `bin`, its output thrown away. -/
def wallTime (bin : String) (args : Array String) : IO Nat := do
  let t₀ ← IO.monoNanosNow
  let child ← IO.Process.spawn { cmd := bin, args, stdout := .null, stderr := .null }
  let _ ← child.wait
  return (← IO.monoNanosNow) - t₀

/-- `line` without a last `, N ms`: the time that builds older than `c17scan --time` print. -/
def dropTime (line : String) : String :=
  let parts := line.splitOn ", "
  if line.endsWith " ms" && parts.length > 1 then ", ".intercalate parts.dropLast else line

/-- What `bin --dump` prints, without the timing on its summary lines. -/
def dump (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := bin, args := #["--dump"] ++ args }
  return "\n".intercalate ((out.stdout.splitOn "\n").map dropTime) ++ out.stderr

/-- Write `bytes` to `path` via a sibling temporary file and `rename`, so concurrent readers or a
mid-write crash never observe a truncated file. -/
def writeBinFileAtomic (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let tmp : System.FilePath := s!"{path}.tmp"
  IO.FS.writeBinFile tmp bytes
  IO.FS.rename tmp path

/-! ## Builds -/

/-- A job of a Lake build and its time in milliseconds, from a line `… Built NAME (TIME)`. -/
def parseBuilt (line : String) : Option (String × Nat) := do
  let [_, rest] := line.splitOn "Built " | none
  let [name, time] := rest.splitOn " (" | none
  let time := (time.dropEnd 1).toString
  let ms ←
    if time.endsWith "ms" then (time.dropEnd 2).toString.toNat?
    else if time.endsWith "s" then
      match (time.dropEnd 1).toString.splitOn "." with
      | [s, f] => some $ s.toNat?.getD 0 * 1000 + ((f ++ "00").take 3).toString.toNat?.getD 0
      | [s] => s.toNat?.map (· * 1000)
      | _ => none
    else none
  return (name, ms)

/-- The modules a Lean file imports. -/
def imports (file : System.FilePath) : IO (List String) := do
  let text ← IO.FS.readFile file
  return (text.splitOn "\n").filterMap fun l =>
    let ws := (l.splitOn " ").filter (· ≠ "")
    match ws with
    | "import" :: m :: _ | "public" :: "import" :: m :: _ => some m
    | _ => none

def moduleFile (m : String) : System.FilePath :=
  System.FilePath.mk (m.replace "." "/") |>.addExtension "lean"

/-- The longest chain of jobs: each module's elaboration after those of its imports, then its C
compilation; with every core free, the build takes at least this long. `jobs` are in the order
Lake finished them, so each module comes after its imports. -/
def criticalPath (jobs : Array (String × Nat)) : IO (Nat × List String) := do
  let mut finish : Std.HashMap String (Nat × List String) := ∅
  let mut best : Nat × List String := (0, [])
  for (job, t) in jobs do
    match job.splitOn ":" with
    | [m] =>
      let deps ← if ← (moduleFile m).pathExists then imports (moduleFile m) else pure []
      let before := deps.foldl (init := ((0, []) : Nat × List String)) fun b d =>
        match finish[d]? with
        | some r => if r.1 > b.1 then r else b
        | none => b
      finish := finish.insert m (before.1 + t, m :: before.2)
    | [m, "c.o"] =>
      if let some r := finish[m]? then
        if r.1 + t > best.1 then best := (r.1 + t, job :: r.2)
    | _ => pure ()
  return (best.1, best.2.reverse)

end Bench
