import C17.Impl.FastPath

/-! # `c17scan`: translation phases 1 to 3 over source files

`c17scan [--dump] [--model] FILE...`, or `c17scan --validate-only FILE...`

Each file is read into a `ByteArray`, checked as UTF-8 (stopping at the
first byte that starts no character), and read through phases 1 to 3: trigraph sequences replaced,
lines spliced, then white space, comments and preprocessing tokens, with physical lines from 0
counted from byte offsets. Phase 3 runs the fast path of `C17.Impl.FastPath`, proved equal to the
verified lexers; `--model` runs the verified lexers alone. `--dump` prints every lexeme. -/

open FiniteStream

structure Stats where
  lines : Nat := 0
  spaces : Nat := 0
  tokens : Nat := 0
  comments : Nat := 0
  undefined : Array (Nat × Nat × Behavior) := #[]

/-- Where a line stands on the way to an `#include` directive (6.10p2, 6.10.2): at its start,
after `#`, after `# include` (so header names are recognized), or elsewhere. -/
inductive Directive where
  | start | hash | include | other

def Directive.next : Directive → String → Directive
  | .start, "#" | .start, "%:" => .hash
  | .hash, "include" => .include
  | _, _ => .other

@[inline] def Directive.after {ρ} [FiniteStream ρ Char] {h : Bool} {origin : ρ}
    (d : Directive) (x : Element h origin) : Directive :=
  match x.kind, d with
  -- only `#` and `%:`, then `include`, matter: other lengths are not read
  | .ppToken, .start => if x.length ≤ 2 then d.next (String.ofList x.read) else .other
  | .ppToken, .hash => if x.length == 7 then d.next (String.ofList x.read) else .other
  | .ppToken, _ | .looseLiteral, _ => .other
  | _, d => d

@[inline] def Stats.add {ρ} [FiniteStream ρ Char] {h : Bool} {origin : ρ}
    (st : Stats) (x : Element h origin) (line offset : Nat) : Stats :=
  let st := if x.kind.isPPToken then { st with tokens := st.tokens + 1 }
    else { st with comments := st.comments + 1 }
  x.undefined.foldl (init := st) fun st b => { st with undefined := st.undefined.push (line, offset, b) }

/-- Phase 3 with physical lines counted from byte offsets, once per lexeme. -/
def scanBytes {ρ} [FiniteStream ρ Char] [ByteOffset ρ] [Phase3 ρ] (a : ByteArray) (dump : Bool) :
    Nat → Directive → LineCounter → ρ → Stats → IO Stats
  | 0, _, _, _, st => pure st
  | fuel + 1, d, lc, p, st => do
    let space := Phase3.space p
    let q := space.after
    let lp := lc.advance a (byteOffset p)
    let lc' := lp.advance a (byteOffset q)
    -- A logical new-line in the white space starts a line; spliced new-lines do not. Only white
    -- space with a new-line byte is read again (`Lexeme.any_eq`).
    let d := if lc'.line != lp.line && space.any (· == '\n') then .start else d
    let st := if space.offset = 0 then st else { st with spaces := st.spaces + 1 }
    match Phase3.element? (d matches .include) q with
    | none => pure { st with lines := (lc'.advance a a.usize).line }
    | some x =>
      let off := (byteOffset q).toNat
      if dump then
        IO.println s!"{lc'.line}:{off} {(byteOffset x.after).toNat - off} {x.kind.name} \
          {repr (String.ofList x.read)}"
      scanBytes a dump fuel (d.after x) lc' x.after (st.add x lc'.line off)

def report (path : String) (bytes : Nat) (ms : Nat) (st : Stats) : IO Unit := do
  IO.println s!"{path}: {bytes} bytes, {st.lines} lines, {st.tokens} preprocessing tokens, \
    {st.comments} comments, {st.spaces} white-space runs, {ms} ms"
  for (line, offset, b) in st.undefined do
    IO.println s!"  {line}:{offset}: {repr b} ({b.ref})"

/-- **UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: a nonempty file must end in a new-line that
no backslash (or `??/`) precedes. -/
def endsBadly (a : ByteArray) : Bool :=
  let n := a.size
  n > 0 && (a[n - 1]! != 10 || (n ≥ 2 && a[n - 2]! == 92) ||
    (n ≥ 4 && a[n - 4]! == 63 && a[n - 3]! == 63 && a[n - 2]! == 47))

set_option maxHeartbeats 1000000 in
/-- Phase 3 over phases 1 and 2: the fast path, or with `model` the verified lexers alone. -/
def scanPhase2 (a : ByteArray) (s : Utf8.Source) (dump model : Bool) (st : Stats) : IO Stats :=
  if model then @scanBytes _ _ _ Phase2.model a dump (a.size + 1) .start {} (Phase2.start s) st
  else scanBytes a dump (a.size + 1) .start {} (Phase2.start s) st

def scanSource (path : String) (a : ByteArray) (args : List String) : IO Stats := do
  match Utf8.Source.check a with
  | .error (.malformed i) =>
    let lc := LineCounter.advance a {} i.toUSize
    throw (IO.userError s!"{path}:{lc.line}: invalid UTF-8 at byte {i}")
  | .error .tooLarge => throw (IO.userError s!"{path}: too large")
  | .ok s =>
    let st : Stats := if endsBadly a then
      { undefined := #[((LineCounter.advance a {} a.usize).line, a.size, .sourceFileEnd)] } else {}
    scanPhase2 a s (args.contains "--dump") (args.contains "--model") st

/-- Time UTF-8 validation alone: ours (`firstError?`, compiled as `firstErrorFast`) and core's
`ByteArray.validateUTF8` (C, in the Lean runtime), each run 20 times. -/
def validateOnly (path : String) : IO Unit := do
  let a ← IO.FS.readBinFile path
  let t₀ ← IO.monoNanosNow
  let mut ok := 0
  for _ in [0:20] do
    if (Utf8.firstError? a).isNone then ok := ok + 1
  let t₁ ← IO.monoNanosNow
  for _ in [0:20] do
    if a.validateUTF8 then ok := ok + 1
  let t₂ ← IO.monoNanosNow
  let mbps (ns : Nat) : Nat := a.size * 20 * 1000 / ns
  IO.println s!"{path}: valid {ok}/40; ours {mbps (t₁ - t₀)} MB/s, core {mbps (t₂ - t₁)} MB/s"

def main (args : List String) : IO UInt32 := do
  try mainCore args catch e => IO.eprintln e; return 1
where mainCore (args : List String) : IO UInt32 := do
  if args.contains "--validate-only" then
    for path in args.filter (!·.startsWith "--") do validateOnly path
    return 0
  for path in args.filter (!·.startsWith "--") do
    let t₀ ← IO.monoMsNow
    let a ← IO.FS.readBinFile path
    let st ← scanSource path a args
    report path a.size ((← IO.monoMsNow) - t₀) st
  return 0
