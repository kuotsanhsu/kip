import Bench.Gen
import Bench.Profile
import Bench.Shrink
import C17.Impl.Scan

/-! # Coverage-guided differential fuzzer

Mutates a seed corpus using `Bench.Gen`'s specification dictionaries, line splices, trigraphs, and
UTF-8 edge bytes, tracks newly covered `(route, kind)` pairs via `Bench.Profile`, and checks that
the fast path (`scanPure`) agrees with the verified model (`Phase2.model`). Any divergence is
automatically shrunk with `Bench.Shrink.ddmin`. -/

namespace Bench.Fuzz

/-- Whether two `Stats` summaries agree on every counter. -/
def statsEq (a b : Stats) : Bool :=
  a.lines == b.lines && a.spaces == b.spaces && a.tokens == b.tokens &&
  a.comments == b.comments && a.undefined == b.undefined

/-- True iff `bytes` is valid UTF-8 and fast-path `scanPure` diverges from `Phase2.model`. -/
def diverges (bytes : ByteArray) : Bool :=
  match Utf8.Source.check bytes with
  | .error _ => false
  | .ok s =>
    let fast := FiniteStream.scanPure s.bytes s.small .start {} (FiniteStream.Phase2.start s)
      0 0 0 #[]
    let model := @FiniteStream.scanPure _ _ _ FiniteStream.Phase2.model
      s.bytes s.small .start {} (FiniteStream.Phase2.start s) 0 0 0 #[]
    !statsEq fast model

/-- Dictionary fragments used by mutation operators. -/
def dictTokens : Array ByteArray :=
  (puncts ++ trigraphs ++ lowerIds ++ assignOps ++ binOps ++
    #["#include ", "L\"", "u8\"", "U\"", "u'", "'", "\"", "//", "/*", "*/",
      "\\\n", "??/\n", "1e+", "0x1.p-", "%:%", "..", "u8x", "??=", "\n"]).map String.toUTF8

/-- Boundary ASCII bytes that trigger fast-path branches and bailouts. -/
def edgeBytes : Array UInt8 :=
  #[0x00, 0x09, 0x0A, 0x20, 0x22, 0x23, 0x25, 0x27, 0x2A, 0x2E, 0x2F, 0x3C, 0x3E, 0x3F, 0x5C]

/-- Malformed or multi-byte UTF-8 fragments. -/
def utf8Fragments : Array ByteArray :=
  #["é".toUTF8, "中".toUTF8, "😀".toUTF8,
    ⟨#[0x80]⟩, ⟨#[0xC0, 0xAF]⟩, ⟨#[0xED, 0xA0, 0x80]⟩, ⟨#[0xE4, 0xB8]⟩]

/-- Apply one random mutation to `seed`, keeping the result within `maxSize` bytes. -/
def mutateOnce (corpus : Array ByteArray) (seed : ByteArray) (maxSize : Nat) : Gen ByteArray := do
  let len := seed.size
  let cut ← if len == 0 then pure 0 else below (len + 1)
  let pre := seed.extract 0 cut
  let suf := seed.extract cut len
  let out ← match ← below 8 with
    | 0 => pure $ pre ++ (← pick dictTokens) ++ suf
    | 1 => pure $ pre ++ (if ← chance 50 then "\\\n" else "??/\n").toUTF8 ++ suf
    | 2 => pure $ pre ++ (← pick trigraphs).toUTF8 ++ suf
    | 3 => pure $ pre ++ (← pick utf8Fragments) ++ suf
    | 4 =>
      if len == 0 then pure ⟨#[← pick edgeBytes]⟩
      else do
        let i ← below len
        let b ← pick edgeBytes
        pure $ if h : i < seed.size then seed.set i b else seed
    | 5 =>
      if len == 0 then pure seed
      else do
        let i ← below len
        let span ← between 1 (min 8 (len - i))
        pure $ seed.extract 0 i ++ seed.extract (i + span) len
    | 6 =>
      if len == 0 then pure seed
      else do
        let i ← below len
        let span ← between 1 (min 16 (len - i))
        pure $ pre ++ seed.extract i (i + span) ++ suf
    | _ =>
      if corpus.isEmpty then pure seed
      else do
        let other ← pick corpus
        if other.size == 0 then pure seed
        else do
          let i ← below other.size
          let span ← between 1 (min 32 (other.size - i))
          pure $ pre ++ other.extract i (i + span) ++ suf
  return if out.size > maxSize then out.extract 0 maxSize else out

/-- Apply 1 to 3 stacked mutations to `seed`. -/
def mutate (corpus : Array ByteArray) (seed : ByteArray) (maxSize : Nat) : Gen ByteArray := do
  let steps ← between 1 3
  let mut cur := seed
  for _ in [0:steps] do
    cur ← mutateOnce corpus cur maxSize
  return cur

/-- Shrink a diverging input via `ddmin` (lines → lexeme/splice chunks → bytes). -/
def shrinkDivergence (input : ByteArray) : IO ByteArray := do
  let fails ← memoizeBytes (pure ∘ diverges)
  let joinFails := fails ∘ joinBytes
  let ls ← ddmin joinFails (lines input)
  let ts ← ddmin joinFails (tokenChunks $ joinBytes ls)
  let bs ← ddmin (fails ∘ ByteArray.mk) (joinBytes ts).data
  return ⟨bs⟩

end Bench.Fuzz
