/-! # Lean `v4.37.0` `List.zip` Specialization Regression

In Lean `v4.36.0`, `List.zip` was a normal definition:
```lean
def zip : List α → List β → List (Prod α β) := zipWith Prod.mk
```
The compiler specialized `List.zipWith Prod.mk` into `l_List_zipWith___at___00List_zip_spec__0`,
avoiding closure allocation and indirect calls through `Prod.mk`.

In Lean `v4.37.0`, `List.zip` became `noncomputable` with a `@[csimp]` replacement:
```lean
noncomputable def zip : List α → List β → List (Prod α β) := zipWith Prod.mk
@[inline] def zipTR : List α → List β → List (Prod α β) := zipWith Prod.mk
@[csimp] theorem zip_eq_zipTR : @zip = @zipTR := ...
```
Rewriting `List.zip` to `List.zipTR` via `@[csimp]` bypasses specialization of `List.zipWith Prod.mk`.
In the emitted C IR for `hasCommentStartZip` below:
- **`v4.36.0`** calls `l_List_zipWith___at___00List_zip_spec__0___redArg` directly.
- **`v4.37.0`** emits a boxed wrapper `hasCommentStartZip___lam__0___boxed`, allocates a static
  closure for `Prod.mk` and an empty `Array` accumulator, and calls the unspecialized
  `l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg`.

On `kip`'s `model_header` benchmark (`C17.Impl.Scanner.Element.headerNameUndefined.comment`), this
caused a +17% fast-path (+14% `--model`) wall-time regression across the single-line `v4.36.0` →
`v4.37.0` toolchain bump (`c4f8547`). Direct recursion (`hasCommentStartRec`) avoids both the
unspecialized `zipWithTR.go` call and the intermediate zipped list allocation, recovering the
regression and beating `v4.36.0` by ~9%. -/

namespace Quirks.Toolchain.Regression

/-- Uses `List.zip` on adjacent pairs: regresses in Lean `v4.37.0` because `@[csimp]` rewrites
`List.zip` to `List.zipTR` and emits an unspecialized `List.zipWithTR.go` call with a boxed
`Prod.mk` closure. -/
@[noinline]
def hasCommentStartZip (s : List Char) : Bool :=
  (s.zip s.tail).any fun (a, b) => a == '/' && (b == '/' || b == '*')

/-- Direct adjacent-pair recursion: zero intermediate list allocation and no `zipWithTR.go`
closure call in `v4.37.0`. -/
@[noinline]
def hasCommentStartRec : List Char → Bool
  | a :: b :: rest => (a == '/' && (b == '/' || b == '*')) || hasCommentStartRec (b :: rest)
  | _ => false

/-- Both implementations compute the same predicate on all character lists. -/
theorem hasCommentStartRec_eq_zip : ∀ s : List Char, hasCommentStartRec s = hasCommentStartZip s
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp [hasCommentStartRec, hasCommentStartZip, hasCommentStartRec_eq_zip (b :: rest)]

#guard hasCommentStartZip "<stdio.h>".toList == false
#guard hasCommentStartZip "<a//b.h>".toList == true
#guard hasCommentStartZip "<a/*b.h>".toList == true
#guard hasCommentStartRec "<stdio.h>".toList == false
#guard hasCommentStartRec "<a//b.h>".toList == true
#guard hasCommentStartRec "<a/*b.h>".toList == true

/-- Microbenchmark comparing `hasCommentStartZip` vs `hasCommentStartRec` over `iters` calls. -/
def bench (iters : Nat := 200000) : IO Unit := do
  let s1 := "<oJw8fe/aimqMHamFd2x.h>".toList
  let s2 := "<Y64dH9bMLR/WhVtNP.h>".toList
  let run (f : List Char → Bool) : IO (Nat × Nat) := do
    let t0 ← IO.monoMsNow
    let mut hits := 0
    for i in [:iters] do
      if f (if i % 2 == 0 then s1 else s2) then
        hits := hits + 1
    let dt := (← IO.monoMsNow) - t0
    return (hits, dt)
  let (hZip, tZip) ← run hasCommentStartZip
  let (hRec, tRec) ← run hasCommentStartRec
  IO.println s!"zip: {tZip} ms (hits={hZip}), rec: {tRec} ms (hits={hRec})"

end Quirks.Toolchain.Regression
