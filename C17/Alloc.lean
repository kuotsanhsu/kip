module

public meta import Lean.Compiler.IR.CompilerM
public meta import Lean.Elab.Command

/-! # A guard against allocation in loops

`#guard_no_alloc f` fails if a round of the loop `f` allocates, in the code that the compiler made
of it. It reads Lean's last intermediate representation (IR), in which every allocation is an
instruction; `performance.md` says what makes the compiler emit one, and how to avoid it. -/

public meta section

open Lean Elab Command

namespace AllocGuard

/-- The parts of the name of a compiled function: what it is a copy of, then, if it was specialized,
where for, from the inside out. `skip._at_.scanPure._at_.scanPhase2.spec_0.spec_3` is the copy of
`skip` for the copy of `scanPure` for `scanPhase2`. -/
def parts (f : Name) : List Name :=
  let isMark | .str _ s => s == "_redArg" || s.startsWith "spec_" | _ => false
  f.components.filter (!isMark ·) |>.splitOn `_at_ |>.map fun cs => privateToUserName $ cs.foldl (· ++ ·) .anonymous

/-- The function that `f` is a copy of, or `f`. -/
def origin (f : Name) : Name := (parts f).headD f

/-- The functions that `b` calls. -/
partial
def calls : IR.FnBody → Array Name
  | .vdecl _ _ (.fap g _) b => #[g] ++ calls b
  | .jdecl _ _ v b => calls v ++ calls b
  | .case _ _ _ cs => cs.flatMap (calls ·.body)
  | b => if b.isTerminal then #[] else calls b.body

/-- How `e` allocates by itself, if it does, and the name by which to allow it, if it has one. -/
def direct? : IR.Expr → Option (Name × String)
  | .ctor i _ => if i.isRef then some (i.name, s!"allocates a `{i.name}`") else none
  | .reuse _ i .. => some (i.name, s!"allocates a `{i.name}`, unless it can take the place of an old one")
  | .pap g _ => some (origin g, s!"allocates a closure of `{origin g}`")
  | .ap .. => some (.anonymous, "calls a function known only at run time")
  | .box t _ => match t with
    | .usize => some (.anonymous, "allocates a box for a `USize`")
    | .uint64 => some (.anonymous, "allocates a box for a `UInt64`")
    | .float | .float32 => some (.anonymous, "allocates a box for a `Float`")
    | _ => none
  | _ => none

/-- Both lists, without what `y` repeats. -/
def union (x y : List String) : List String := x ++ y.filter (!x.contains ·)

variable (find? : Name → Option IR.FnBody) (allowed : Array Name)

mutual

/-- How `e` allocates, by itself or in a function it calls, if it does: what was not `seen` yet. A
constant is evaluated only once. -/
partial
def how? (e : IR.Expr) : StateM NameSet (Option String) := do
  if let some (c, h) := direct? e then
    return if allowed.contains c then none else some h
  let .fap g ys := e | return none
  if ys.isEmpty || allowed.contains (origin g) || (← get).contains g then return none
  modify (·.insert g)
  let some b := find? g | return none
  return (← howBody? b).map (s!"calls `{origin g}`, which {·}")

/-- How some path through `b` allocates, if one does. -/
partial
def howBody? : IR.FnBody → StateM NameSet (Option String)
  | .vdecl _ _ e b => do if let some h ← how? e then return some h else howBody? b
  | .jdecl _ _ v b => do if let some h ← howBody? v then return some h else howBody? b
  | .case _ _ _ cs => cs.findSomeM? (howBody? ·.body)
  | b => if b.isTerminal then return none else howBody? b.body

end

/-- How the paths through `b` that go round, to a call of one of `loop`, allocate: `none` if no path
goes round. `js` says the same of the join points in scope. -/
partial
def round (loop : Array Name) (js : List (IR.Index × Option (List String))) :
    IR.FnBody → StateM NameSet (Option (List String))
  | .vdecl _ _ e b => do
    let again := if let .fap g _ := e then loop.contains g else false
    let some hs := (← round loop js b) <|> if again then some [] else none | return none
    if again then return some hs
    return some $ union (← how? find? allowed e).toList hs
  | .jdecl j _ v b => do round loop ((j.idx, ← round loop js v) :: js) b
  | .case _ _ _ cs => cs.foldlM (init := none) fun acc c =>
    return match acc, ← round loop js c.body with
      | none, r | r, none => r
      | some x, some y => some (union x y)
  | .jmp j _ => return (js.lookup j.idx).join
  | b => if b.isTerminal then return none else round loop js b.body

/-- The functions that call one another in a circle through `f`: none if `f` is no loop. They are
those that `f` reaches and, following the calls among these backwards, those that reach `f`. -/
partial
def circle (f : Name) : Array Name :=
  let rec reach (next : Name → Array Name) (g : Name) (seen : NameSet) : NameSet :=
    (next g).foldl (init := seen) fun seen h => if seen.contains h then seen else reach next h (seen.insert h)
  let calls g := (find? g).elim #[] calls
  let after := reach calls f {}
  if !after.contains f then #[] else
  let callers : NameMap (Array Name) := after.toArray.foldl (init := {}) fun m g =>
    (calls g).foldl (init := m) fun m h => m.insert h ((m.find? h |>.getD #[]).push g)
  (reach (callers.find? · |>.getD #[]) f {}).toArray

/-- The loops that `f` was compiled to, each as its circle: the copies of `f`, or `f` itself if it
was not specialized; or, if none of these is a loop, the loops compiled for it, such as that of a
`for`. -/
def loops (names : Array (Name × List Name)) (f : Name) : Array (Array Name) :=
  let pick p := names.filter (p ·.snd) |>.map (circle find? ·.fst) |>.filter (!·.isEmpty)
  let orElse (ls : Array (Array Name)) (p : List Name → Bool) := if ls.isEmpty then pick p else ls
  orElse (orElse (pick fun ps => ps.length > 1 && ps.head? == some f) (·.head? == some f)) (·[1]? == some f)

/-- The compiled functions of this module and of those it imports, but for Lean's, with the parts of
their names. -/
def functions (env : Environment) : Array (Name × List Name) :=
  let here := IR.declMapExt.getState env |>.foldl (init := #[]) fun ds _ d => ds.push d
  let all := env.header.moduleNames.zipIdx.foldl (init := here) fun ds (m, i) =>
    if [`Init, `Std, `Lean].contains m.getRoot then ds else ds ++ IR.declMapExt.getModuleIREntries env i
  all.map fun d => (d.name, parts d.name)

end AllocGuard

open AllocGuard in
/-- `#guard_no_alloc f g` fails if a round of the loop `f` or `g` allocates: on any path through its
compiled code that goes round again, in every copy that the compiler specialized, in the functions
that it calls too. `f` may also be a function with a loop in it, such as a `for`.

`#guard_no_alloc f allowing g C` accepts what the function `g` allocates, and values of the
constructor `C`: name there what is rare. What the runtime allocates is not seen: a longer array, or
a `Nat` from 2^63 up. -/
syntax (name := guardNoAlloc) "#guard_no_alloc" (ppSpace ident)+ (" allowing" (ppSpace ident)+)? : command

open AllocGuard in
elab_rules : command
  | `(#guard_no_alloc $fs* $[allowing $gs*]?) => liftCoreM do
    let env ← getEnv
    let name (i : Ident) : CoreM Name :=
      try privateToUserName <$> realizeGlobalConstNoOverload i catch _ => return i.getId
    let find? g := match IR.findEnvDecl env g with | some (.fdecl (body := b) ..) => some b | _ => none
    let allowed ← (gs.getD #[]).mapM name
    let names := functions env
    for f in fs do
      let ls := loops find? names (← name f)
      if ls.isEmpty then throwErrorAt f "no loop was compiled for `{f.getId}`"
      let hs := ls.flatMap (fun loop => loop.map (loop, ·)) |>.foldl (init := []) fun hs (loop, g) =>
        union hs $ ((find? g).bind fun b => (round find? allowed loop [] b |>.run' {} : Id _)).getD []
      unless hs.isEmpty do
        logErrorAt f m!"a round of the loop `{f.getId}` can allocate: it{MessageData.joinSep (hs.map (m!"\n• {·}")) ""}"
