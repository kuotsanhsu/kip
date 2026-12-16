module

public import C17.Impl.Scan

@[expose] public section

/-! # `c17scan`: translation phases 1 to 3 over source files

`c17scan [--dump] [--model] FILE...`, or `c17scan --validate-only FILE...`

Each file is read into a `ByteArray`, checked as UTF-8 (stopping at the
first byte that starts no character), and read through phases 1 to 3: trigraph sequences replaced,
lines spliced, then white space, comments and preprocessing tokens, with physical lines from 0
counted from byte offsets. Phase 3 runs the fast path of `C17.Impl.FastPath`, proved equal to the
verified lexers; `--model` runs the verified lexers alone. `--dump` prints every lexeme. -/

def report (path : String) (bytes : Nat) (ms : Nat) (st : Stats) : IO Unit := do
  println! "{path}: {bytes} bytes, {st.lines} lines, {st.tokens} preprocessing tokens, \
    {st.comments} comments, {st.spaces} white-space runs, {ms} ms"
  for (line, offset, b) in st.undefined do
    println! "  {line}:{offset}: {repr b} ({b.ref})"

def main (args : List String) : IO UInt32 := try
  let unknown := args.filter fun s =>
    s.startsWith "--" && s != "--dump" && s != "--model" && s != "--validate-only"
  if let flag :: _ := unknown then
    throw (IO.userError s!"c17scan: unknown option: {flag}\n\
      usage: c17scan [--dump] [--model] [--validate-only] FILE...")
  if args.contains "--validate-only" then
    for path in args.filter fun s => !s.startsWith "--" do
      let a ← IO.FS.readBinFile path
      let t₀ ← IO.monoNanosNow
      let err? := Utf8.firstError? a
      let t₁ ← IO.monoNanosNow
      let coreOk := a.validateUTF8
      let t₂ ← IO.monoNanosNow
      let mbps (ns : Nat) : Nat := if ns == 0 then 0 else a.size * 1000 / ns
      let nsOurs := t₁ - t₀
      let nsCore := t₂ - t₁
      println! "{path}: {a.size} bytes; ours {err?.isNone} \
        ({nsOurs / 1000000}.{(nsOurs / 10000) % 100} ms, {mbps nsOurs} MB/s), core {coreOk} \
        ({nsCore / 1000000}.{(nsCore / 10000) % 100} ms, {mbps nsCore} MB/s)"
  else
    for path in args.filter fun s => !s.startsWith "--" do
      let t₀ ← IO.monoMsNow
      let a ← IO.FS.readBinFile path
      match Utf8.Source.check a with
      | .error (.malformed i) =>
        let {line, ..} := LineCounter.advance a {} i.toUSize
        throw (IO.userError s!"{path}:{line}: invalid UTF-8 at byte {i}")
      | .error .tooLarge => throw (IO.userError s!"{path}: too large")
      | .ok s =>
        let st :=
          if endsBadly a then
            let t := ((LineCounter.advance a {} a.usize).line, a.size, .sourceFileEnd)
            { undefined := #[t] }
          else {}
        let st ← FiniteStream.scanPhase2 s (args.contains "--dump") (args.contains "--model") st
        let t₁ ← IO.monoMsNow
        report path a.size (t₁ - t₀) st
  return 0
catch e =>
  IO.eprintln e
  return 1
