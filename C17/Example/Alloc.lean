import C17.Alloc
import C17.Impl.Phase3.Source

/-! # Loops that do not allocate

The loops of `c17scan` by name, and the rules of `performance.md` by example. -/

/-! ## The loops of `c17scan` -/

-- Over bytes.
#guard_no_alloc ByteArray.foldBlock Utf8.firstErrorFast.loop countNewLines.go hasNewLine.go
#guard_no_alloc FiniteStream.Phase2.skip FiniteStream.Phase2.skipBlock
-- Over characters: only the character after a splice comes in a pair.
#guard_no_alloc Automaton.loop FiniteStream.Lexer.scanSat FiniteStream.Lexer.blockComment.close
  FiniteStream.any FiniteStream.isWord allowing FiniteStream.Splices.backslash
-- Over lexemes: only where the fast path gives up, where behavior is undefined, and at a header
-- name.
#guard_no_alloc FiniteStream.Phase3.run allowing FiniteStream.Phase2.space FiniteStream.element?
  FiniteStream.Splices.backslash LineCounter.mk List.foldl
  FiniteStream.read FiniteStream.Element.headerNameCharacters

/-! ## The rules of `performance.md` -/

namespace Alloc

variable (a : ByteArray)

-- 1. A `for` keeps several variables in a pair, a new one each round.
def count : Nat × Nat := Id.run do
  let mut m := 0
  let mut n := 0
  for b in a do
    if b == 10 then m := m + 1 else n := n + 1
  return (m, n)
/--
error: a round of the loop `count` can allocate: it
• allocates a `Prod.mk`
-/
#guard_msgs in
#guard_no_alloc count

partial
def count' (i m n : Nat) : Nat × Nat :=
  if h : i < a.size then
    bif a[i] == 10 then count' (i + 1) (m + 1) n else count' (i + 1) m (n + 1)
  else (m, n)
#guard_no_alloc count'

-- 2. A function that is called returns its `Option` or pair in memory; inlined, or given a
-- continuation, it returns nothing.
partial
def sum (i : Nat) (n : UInt8) : UInt8 :=
  match next? i with
  | some (b, i) => sum i (n + b)
  | none => n
where
  @[noinline]
  next? (i : Nat) : Option (UInt8 × Nat) :=
    if _ : i < a.size then some (a[i], i + 1) else none
/--
error: a round of the loop `sum` can allocate: it
• calls `Alloc.sum.next?`, which allocates a `Prod.mk`
-/
#guard_msgs in
#guard_no_alloc sum

partial
def sum' (n : UInt8) : Nat → UInt8 := next n fun b => sum' (n + b)
where
  @[inline]
  next {α} (stop : α) (k : UInt8 → Nat → α) (i : Nat) : α :=
    if _ : i < a.size then k a[i] (i + 1) else stop
#guard_no_alloc sum'

-- 3. A function that takes a function calls it blindly, unless it is specialized.
@[noinline]
partial
def fold (f : UInt8 → UInt8 → UInt8) (i : Nat) (n : UInt8) : UInt8 :=
  if h : i < a.size then fold f (i + 1) (f n a[i]) else n
/--
error: a round of the loop `fold` can allocate: it
• calls a function known only at run time
-/
#guard_msgs in
#guard_no_alloc fold

@[specialize]
partial
def fold' (f : UInt8 → UInt8 → UInt8) (i : Nat) (n : UInt8) : UInt8 :=
  if h : i < a.size then fold' f (i + 1) (f n a[i]) else n
/-- Never called: it makes the compiler specialize `fold'`. -/
def or : UInt8 := fold' a (· ||| ·) 0 0
#guard_no_alloc fold'

-- 4. A `USize` needs a box in a constructor, not as an argument.
partial
def last (i : USize) (r : Option USize) : Option USize :=
  if h : i.toNat < a.size then last (i + 1) (bif a[i] == 10 then some i else r) else r
/--
error: a round of the loop `last` can allocate: it
• allocates a box for a `USize`
• allocates a `Option.some`
-/
#guard_msgs in
#guard_no_alloc last

partial
def last' (i r : USize) : USize :=
  if h : i.toNat < a.size then last' (i + 1) (if a[i] == 10 then i + 1 else r) else r
#guard_no_alloc last'

/-- error: no loop was compiled for `or'` -/
#guard_msgs in
#guard_no_alloc or'

end Alloc
