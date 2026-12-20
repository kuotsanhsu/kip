import C17.Impl.Scan

/-! # Reads, counted by layer

The lexers are written for any stream, so the code that runs over phases 1 and 2 can run, unchanged,
over a stream that counts what is asked of it. `Counted k ρ` is `ρ` with every `next?` counted at
layer `k`. Put between the layers of `Phase2`, it counts how many characters each layer is asked
for: the cursor's decodes (layer 0), the trigraph layer's reads (1), and the characters the lexers
ask the splice layer for (2), against what reading the file through once asks of each. A lexeme's
reads are the counts after it less those before, so a lexer that reads its input twice shows as
twice its length.

This is the verified lexers' count: `Counted` has no fast path. The counting streams are
specialized here, in `c17bench`; `c17scan` never instantiates them, and runs what it ran before. -/

namespace Bench

open FiniteStream

/-- The reads counted so far, one counter per layer. -/
initialize readCounts : IO.Ref (Array Nat) ← IO.mkRef #[0, 0, 0]

@[noinline]
unsafe def tickImpl {α : Type} (k : Nat) (x : α) : α :=
  unsafeBaseIO do readCounts.modify (·.modify k (· + 1)); return x

/-- `x`; when it is computed, one more read is counted at layer `k`. -/
@[implemented_by tickImpl]
def tick {α : Type} (k : Nat) (x : α) : α := x

@[noinline]
unsafe def snapshotImpl {α : Type} (x : α) : α × Array Nat :=
  unsafeBaseIO do return (x, ← readCounts.get)

/-- `x`, and the counts as they stand once `x` is computed: `x` is the argument, so it is computed
before the counts are read, and what uses `x` afterwards uses this call's result. -/
@[implemented_by snapshotImpl]
def snapshot {α : Type} (x : α) : α × Array Nat := (x, #[])

/-- `ρ`, with each `next?` counted at layer `k`. -/
structure Counted (k : Nat) (ρ : Type) where
  inner : ρ

variable {ρ : Type} [FiniteStream ρ Char] {k : Nat}

@[inline]
def Counted.next? (s : Counted k ρ) : Option (Char × Counted k ρ) :=
  tick k $ (FiniteStream.next? s.inner).map fun (c, t) => (c, ⟨t⟩)

instance : FiniteStream (Counted k ρ) Char where
  next? := Counted.next?
  toList s := toList s.inner
  toList_eq s := by
    rw [toList_eq s.inner]; unfold Counted.next? tick; cases FiniteStream.next? s.inner <;> rfl

instance [ByteOffset ρ] : ByteOffset (Counted k ρ) := ⟨byteOffset ∘ Counted.inner⟩

/-- Phases 1 and 2 with a counter under each layer. -/
abbrev Stack (s : Utf8.Source) :=
  Counted 2 (Splices (Counted 1 (Trigraphs (Counted 0 (Utf8.Cursor s)))))

def Stack.start (s : Utf8.Source) : Stack s := ⟨⟨⟨⟨⟨.start s⟩⟩⟩⟩⟩

/-- What a file's reads add up to. Kinds: white space, block, line and partial comments,
preprocessing tokens, loose literals, and the end, where `element?` finds nothing. -/
structure Reads where
  /-- Per layer, everything read. -/
  total : Array Nat := #[0, 0, 0]
  /-- Per layer, what reading the file through once reads (`FiniteStream.drop`). -/
  once : Array Nat := #[0, 0, 0]
  /-- Characters of phase 2: the lengths of the lexemes. -/
  chars : Nat := 0
  /-- Per kind: lexemes, characters, reads asked of the splice layer. -/
  kinds : Array (Nat × Nat × Nat) := .replicate 7 (0, 0, 0)
  /-- The lexemes read most beyond their length: excess reads, reads, length, spelling. -/
  worst : Array (Nat × Nat × Nat × String) := #[]
  /-- Per layer, what the driver read on its own (new-lines in white space, `#include`), which is
  left out of the kinds. -/
  driver : Array Nat := #[0, 0, 0]
  deriving Inhabited

def kindNames : Array String :=
  #["white space", "block comment", "line comment", "partial comment", "pp-token", "loose literal",
    "end"]

def Reads.add (r : Reads) (kind reads len : Nat) (text : String) (top : Nat) : Reads :=
  let r := { r with chars := r.chars + len
                    kinds := r.kinds.modify kind fun (n, c, x) => (n + 1, c + len, x + reads) }
  if kind == 0 || kind == 6 || reads ≤ len then r
  else
    let w := (r.worst.push (reads - len, reads, len, text)).qsort (·.1 > ·.1)
    { r with worst := w.extract 0 top }

def elementKind : Element.Kind → Nat
  | .blockComment => 1 | .lineComment => 2 | .partialComment => 3 | .ppToken => 4
  | .looseLiteral => 5

/-- `b - a`, layer by layer. -/
def delta (a b : Array Nat) : Array Nat := (b.zip a).map Nat.sub.uncurry

/-- `b[2] - a[2]`, panic-free. -/
def layer2 (a b : Array Nat) : Nat := b[2]?.getD 0 - a[2]?.getD 0

def Reads.addDriver (r : Reads) (d : Array Nat) : Reads :=
  { r with driver := (r.driver.zip d).map Nat.add.uncurry }

/-- Phase 3 by the verified lexers over `p`, as `scanPure` reads it, counting each lexeme's reads;
`c` holds the counts before it. What `scanPure` reads besides the lexers (white space with a
new-line byte, read again for a new-line; header names, read again for undefined behavior) is
counted apart, and the spellings come from the file's bytes, not from the counted stream. -/
def readsLoop {s : Utf8.Source} (top : Nat) (d : Directive) (p : Stack s) (c : Array Nat)
    (r : Reads) : Reads :=
  let (space, c₁) := snapshot (Phase3.space p)
  let r := r.add 0 (layer2 c c₁) space.offset "" top
  let q := space.after
  let (d, c₂) := snapshot $
    if d matches .start then d
    else if hasNewLine s.bytes s.small (byteOffset p) (byteOffset q) && space.any (· == '\n') then
      Directive.start
    else d
  let r := r.addDriver (delta c₁ c₂)
  let (e, c₃) := snapshot (FiniteStream.element? (d matches .include) q)
  match e with
  | none =>
    let r := r.add 6 (layer2 c₂ c₃) 0 "" top
    { r with total := delta r.driver c₃ }
  | some x =>
    let i := (byteOffset q).toNat
    let text := String.fromUTF8? (s.bytes.extract i (min (i + 40) (byteOffset x.after).toNat))
    let r := r.add (elementKind x.kind) (layer2 c₂ c₃) x.toPos.offset (text.getD "") top
    let ((d, _), c₄) := snapshot (d.after x, x.undefined.length)
    readsLoop top d x.after c₄ (r.addDriver (delta c₃ c₄))
termination_by (toList p).length
decreasing_by exact Element.shorter space x

/-- The reads of phase 3 over `bytes`, by the verified lexers. -/
def reads (bytes : ByteArray) (top : Nat) : IO (Except String Reads) := do
  match Utf8.Source.check bytes with
  | .error (.malformed i) => return .error s!"invalid UTF-8 at byte {i}"
  | .error .tooLarge => return .error "too large"
  | .ok s =>
    readCounts.set #[0, 0, 0]
    let (_, once) := snapshot (FiniteStream.drop (Stack.start s) (s.bytes.size + 1))
    readCounts.set #[0, 0, 0]
    return .ok $ readsLoop top .start (Stack.start s) #[0, 0, 0] { once }

end Bench
