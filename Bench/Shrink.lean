import Bench.Run

/-! # Shrinking a failing case

Delta debugging (Zeller and Hildebrandt, "Simplifying and Isolating Failure-Inducing Input", IEEE
TSE 28(2), 2002): given an input on which a test fails, `ddmin` removes ever smaller pieces of it,
keeping each removal after which the test still fails, until no single piece can go. What is left
is *1-minimal*: removing any one element of it makes the test pass.

The tests that `c17bench shrink` runs are deterministic, which is what makes this work: whether two
dumps differ, and how many instructions callgrind counts, are the same on every run. A test on wall
time would pass and fail by chance, and the search would wander. -/

namespace Bench

variable {α : Type}

/-- `xs` cut into `n` pieces of nearly equal length, in order. -/
def chunks (xs : Array α) (n : Nat) : Array (Array α) :=
  (List.range n).toArray.map fun i => xs.extract (i * xs.size / n) ((i + 1) * xs.size / n)

/-- The pieces of `cs` but the `i`th, joined in order. -/
def without (cs : Array (Array α)) (i : Nat) : Array α :=
  (if h : i < cs.size then cs.eraseIdx i else cs).foldl (· ++ ·) #[]

/-- **ddmin**: a 1-minimal part of `xs` on which `fails` holds, given that it holds on `xs`, with
`xs` cut into `n` pieces to start. It tries each piece, then each piece's complement (skipped when
`n` is 2, where it is the other piece), and cuts finer when neither fails. Not proved to terminate:
each step makes `xs` shorter or `n` larger, up to `xs.size`. -/
partial def ddmin {m : Type → Type} [Monad m] (fails : Array α → m Bool) (xs : Array α)
    (n : Nat := 2) : m (Array α) := do
  if xs.size < 2 then return xs
  let cs := chunks xs n
  for c in cs do
    if !c.isEmpty && c.size < xs.size then
      if ← fails c then return ← ddmin fails c 2
  if n > 2 then
    for i in [0:cs.size] do
      let r := without cs i
      if r.size < xs.size then
        if ← fails r then return ← ddmin fails r (max (n - 1) 2)
  if n < xs.size then ddmin fails xs (min (2 * n) xs.size) else return xs

-- Two elements together cause the failure: both are found, and nothing else is kept.
#guard (ddmin (m := Id) (fun xs => xs.contains 3 && xs.contains 17) (List.range 20).toArray).run ==
  #[3, 17]
-- A failure that needs a run of three keeps the run.
#guard (ddmin (m := Id) (fun xs => (xs.toList.splitBy (· + 1 == ·)).any (·.length ≥ 3))
  #[1, 5, 6, 7, 9, 2]).run == #[5, 6, 7]

/-- The lines of `b`, each with its new-line. -/
def lines (b : ByteArray) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut start := 0
  for h : i in [0:b.size] do
    if b[i] == 0x0A then
      out := out.push $ b.extract start (i + 1)
      start := i + 1
  if start < b.size then out := out.push $ b.extract start b.size
  return out

def joinBytes (xs : Array ByteArray) : ByteArray := xs.foldl (· ++ ·) .empty

/-- Split `b` into coarse lexeme/splice units so `ddmin` keeps `\\\n`, `??/\n`, and `??X` intact
and shrinks tokens/white-space runs faster than byte-by-byte removal. -/
def tokenChunks (b : ByteArray) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut i := 0
  let isWord (c : UInt8) :=
    (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5A) ||
    (c >= 0x61 && c <= 0x7A) || c == 0x5F
  let isWs (c : UInt8) := c == 0x20 || (c >= 0x09 && c <= 0x0D)
  while h : i < b.size do
    let start := i
    let c := b[i]
    if c == 0x5C && b[i + 1]? == some 0x0A then
      i := i + 2
    else if c == 0x3F && b[i + 1]? == some 0x3F && b[i + 2]? == some 0x2F &&
        b[i + 3]? == some 0x0A then
      i := i + 4
    else if c == 0x3F && b[i + 1]? == some 0x3F && i + 2 < b.size then
      i := i + 3
    else if isWord c then
      while hw : i < b.size do
        if !isWord b[i] then break
        i := i + 1
    else if isWs c then
      while hs : i < b.size do
        if !isWs b[i] then break
        i := i + 1
    else
      i := i + 1
    out := out.push $ b.extract start i
  return out

/-- Wrap `f` with a `Std.HashMap` cache so repeated subsets in `ddmin` are not re-tested. -/
def memoizeBytes (f : ByteArray → IO Bool) : IO (ByteArray → IO Bool) := do
  let cache ← IO.mkRef (∅ : Std.HashMap ByteArray Bool)
  return fun bs => do
    if let some r := (← cache.get)[bs]? then return r
    let r ← f bs
    cache.modify (·.insert bs r)
    return r

end Bench
