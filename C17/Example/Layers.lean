import Lean.Elab.Command
import C17.Decidable
import C17.Impl.ByteArray
import C17.Impl.IntegerConstantLexer
import C17.Impl.Iter
import C17.Impl.Loc
import C17.Impl.Scan.Collect
import C17.Proof.Lines
import C17.Proof.Scan
import C17.Proof.Scanner
import C17.Proof.Utf8
import C17.Spec

/-! # No IO in the core

The specification, the implementation and the proofs name neither `IO` nor what it is made of
(`design.md`): what goes in or out does so in `Cli`. The modules checked are all that the imports
above reach, but for the examples and the tools. -/

open Lean

/-- The constants of IO. -/
def isIO (n : Name) : Bool := n.getRoot == `IO || [``EIO, ``BaseIO, ``EST, ``ST, ``unsafeIO, ``unsafeEIO, ``unsafeBaseIO].contains n

/-- The constants of `C17` that use IO, with the first one each uses. -/
def usesOfIO (env : Environment) : Array (Name × Name) :=
  env.constants.fold (init := #[]) fun bad n c =>
    match env.getModuleIdxFor? n >>= (env.header.moduleNames[·]?) with
    | some m =>
      if `C17 |>.isPrefixOf m then
        let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants))
        (used.find? isIO).elim bad fun k => bad.push (n, k)
      else bad
    | none => bad

run_meta
  let bad := usesOfIO (← getEnv)
  unless bad.isEmpty do throwError "IO in the core: {bad}"
