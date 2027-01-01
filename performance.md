# Performance

What makes the code that Lean compiles fast, and what makes this project build fast. Measured on Lean v4.37.0: these are habits of one compiler, so check its output rather than trust the list.

## Loops that do not allocate

The numbers are instructions per byte of a small loop over 1 MB.

1. **Keep what a loop changes in separate arguments** of a recursive function. A `for` with one `let mut` costs 56; with two it keeps them in a new pair each round, 283. The recursive function costs 32, and 71 if it takes them in a structure.
2. **Do not return an `Option`, a pair or a structure from a function that is called in the loop.** Inline it, or give it a continuation that takes the parts as arguments (e.g. `Phase3.space`, `Phase3.element`). This took `c17scan` from 802,180 allocations to 25,000 on the source of Lua.
3. **Put `@[specialize]` on a function that takes a function or an instance**, or `@[inline]` if it has no loop: 41 against 99. Unspecialized, it calls its argument through a closure, and boxes what it passes.
4. **Know which types need a box.** `UInt8`, `UInt16`, `UInt32`, `Char`, `Bool` and enumerations never do. `USize`, `UInt64` and `Float` are free as arguments but need a box in a constructor, `some` included.
5. **Index with `USize`**, with a proof that it does not wrap (`C17.Data.USize`): 18 against 32 for `Nat`, which does not allocate below 2^63 but is checked at each step.
6. **Carry proofs freely.** They are erased, and a structure with one field that is not a proof is that field.
7. **Match a value where it is built.** Then the compiler joins the two and never builds it, if nothing is computed in between: `Automaton.runN` takes its step last for this. It joins constructors, not comparisons of numbers, so return a constructor (`Automaton.Step`) rather than a code to compare.
8. **Encode "nothing yet" in an argument there is**, such as a count of 0 (`Automaton.last`), rather than in an `Option` or one more flag.
9. **Bind what `next?` returns in a `match`**, not by `Option.elim` and projections, which box it.
10. **Keep one reference to an array** that you change; with two, each change copies it. (Not measured here.)

To check:

* `#guard_no_alloc f` (`C17.Alloc`) fails if a round of the loop `f` allocates, in the functions it calls too. `C17.Example.Alloc` guards the loops of `c17scan` with it, and shows rules 1–4 by example; `lake test` runs it. A new hot loop belongs there.
* `c17bench ir --check` fails if a specialized function still calls one it does not know, or if the C compiler does not vectorize the folds over bytes.
* `c17bench instr` counts the instructions of whole runs.

To vectorize a loop over bytes, write it as a `ByteArray.foldBlock`.

## Builds

A module costs 0.12 s to start Lean and 0.05 s to compile its C before anything in it is read, and an importer waits for all of it. So a module should be worth its start, and hold nothing that its importers wait for in vain.

* **Import privately** what only proofs and bodies need: an importer is rebuilt when what it imports, directly or through `public import`s, exports something new. `lake shake` lists imports that are not needed or need not be public; `-- shake: keep` marks those it is wrong about.
* **Pass what compiles slowly as an argument** to what need not wait for it (e.g. `Phase2.fast`, which takes the verified lexers of `C17.Impl.Model`).
* **List a module under `Cold` in `lakefile.toml`** if its own C never runs, as that of generic and inlined functions: it compiles without optimization, four times as fast.

Forms that took Lean 30 to 600 ms each here, and what to write instead:

* `e ▸ h`, or `congrArg (· ++ x) e`, between terms that the unifier can unfold, such as byte arrays: state the step for variables first (e.g. `of_append` in `Utf8.valid_rest_iff`).
* `nofun` for a function of several arguments: match the one that is impossible (e.g. `follow_ok` in `Lexer.sat`).
* A pattern `rfl` for an equation between fields of two structures: `cases` (e.g. `Utf8.Cursor.ext`).
* `termination_by` without `decreasing_by` where the decrease is not plain: give the proof.
* `rw [f]; split` on a recursive `f`, and its termination proof again: `f.induct_unfolding` (e.g. `Utf8.loop_eq`).
* `decide` on lists of words: `decide +kernel`.

To check: `c17bench build` gives the critical path, and `c17bench elab` the slowest steps.
