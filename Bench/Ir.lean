/-! # The C the compiler emits, by Lean declaration

Lean compiles each declaration to one C function, named by `Name.mangle`, in a `.c` file per module
under `.lake/build/ir`. Reading those files answers questions that otherwise take a profiler or a
debugger, and needs nothing to run: how large each specialized lexer is, where it allocates, and
whether it calls code that was not specialized.

The package symbol prefix (e.g. `lp_kip_`) is extracted programmatically from the canary symbol
`Bench_cFunctions(` in `Bench/Ir.c` rather than assumed; fallback prefixes are used only when
inspecting an `ir` directory that does not contain `Bench/Ir.c`. -/

namespace Bench

/-- `s` read as a mangled name (`Name.mangle n ""`, Lean 4.37), printed with dots: `_` separates
components, `__` is an underscore, `_xHH`, `_uHHHH` and `_UHHHHHHHH` are characters, `_N_` a
numeric component, and `_00` starts a component that would otherwise be ambiguous. -/
def demangle (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut acc := ""
  let mut u := 0
  let mut i := 0
  let hex (k : Nat) (j : Nat) : Option Nat :=
    (List.range k).foldl (init := some 0) fun o d => do
      let v ← o
      let c ← cs[j + d]?
      if c.isDigit then some $ v * 16 + (c.toNat - 48)
      else if 'a' ≤ c ∧ c ≤ 'f' then some $ v * 16 + (c.toNat - 87)
      else none
  while h : i < cs.size do
    let c := cs[i]
    if c == '_' then
      u := u + 1; i := i + 1
    else if u % 2 == 0 then
      acc := acc.pushn '_' (u / 2) |>.push c; u := 0; i := i + 1
    else
      let lit := "".pushn '_' (u / 2)
      if c == '0' && cs[i + 1]? == some '0' then
        out := out ++ acc ++ lit ++ "."; acc := ""; u := 0; i := i + 2
      else if c.isDigit then
        out := out ++ acc ++ lit ++ "."
        let mut n := ""
        while h' : i < cs.size do
          let d := cs[i]
          if !d.isDigit then break
          n := n.push d; i := i + 1
        acc := n; u := 0
        if cs[i]? == some '_' then i := i + 1  -- the `_` that ends a number
        out := out ++ acc ++ "."; acc := ""
      else if let (some v, true) := (hex (if c == 'x' then 2 else if c == 'u' then 4 else 8)
          (i + 1), c == 'x' || c == 'u' || c == 'U') then
        let k := if c == 'x' then 2 else if c == 'u' then 4 else 8
        acc := acc ++ lit |>.push (Char.ofNat v); u := 0; i := i + 1 + k
      else
        out := out ++ acc ++ "."; acc := lit.push c; u := 0; i := i + 1
  return (out ++ acc.pushn '_' (u / 2)).replace ".." "."

#guard demangle "FiniteStream_Lexer_runNCold" == "FiniteStream.Lexer.runNCold"
#guard demangle "Phase2_element_x3f" == "Phase2.element?"
#guard demangle "Bench_route__boxed" == "Bench.route_boxed"

/-- One C function: its name, Lean's when it is the project's, and what its body does. -/
structure CFun where
  module : String
  name : String
  lines : Nat
  /-- Constructors, closures and boxed `USize`, `UInt64` and `Float`: each a heap allocation. -/
  allocs : Nat
  /-- Calls of a closure, `lean_apply_N`: an unknown function called through a pointer. -/
  closureCalls : Nat
  /-- Calls of a function lifted out of a lexer (`_elam_`) that was not specialized: generic
  code, passed the stream's instance as a record of functions. -/
  generic : Nat
  deriving Inhabited

/-- How often `sub` occurs in `s`. -/
def occurrences (s sub : String) : Nat := (s.splitOn sub).length - 1

/-- The identifiers in `s` that are called, as in `f(`. -/
def callees (s : String) : List String :=
  ((s.splitOn "(").dropLast.map fun pre =>
    String.ofList (pre.toList.reverse.takeWhile (fun c => c.isAlphanum || c == '_')).reverse)
  |>.filter (· ≠ "")

/-- Fallback package prefixes when `Bench/Ir.c` is absent from an `ir` directory (e.g. an older build). -/
def fallbackPrefixes : List String := ["lp_kip_", "lp_c17_"]

/-- Extract the package symbol prefix (e.g. `lp_kip_`) from the generated C for `Bench.Ir` by
locating the canary symbol `<prefix>Bench_cFunctions(`. -/
def extractPrefix? (text : String) : Option String :=
  match text.splitOn "Bench_cFunctions(" with
  | pre :: _ :: _ =>
    let tok := String.ofList (pre.toList.reverse.takeWhile fun c => c.isAlphanum || c == '_').reverse
    if tok.isEmpty then none else some tok
  | _ => none

#guard extractPrefix? "LEAN_EXPORT lean_object* lp_kip_Bench_cFunctions(lean_object*, lean_object*);" ==
  some "lp_kip_"
#guard extractPrefix? "static lean_object* lp_foo_Bench_cFunctions(lean_object* a) {" ==
  some "lp_foo_"
#guard extractPrefix? "int main(void) { return 0; }" == none

/-- The project's functions in one `.c` file, `module` its path under the `ir` directory, matching
any symbol prefix in `prefixes`. Lean writes its C with every brace in column 0, so a body is found
by counting braces from its header, a line that starts with `LEAN_EXPORT` or `static`, has a `(`,
and is not a declaration (`;`). -/
def cFunctions (module text : String) (prefixes : List String := fallbackPrefixes) : Array CFun :=
  Id.run do
  let ls := (text.splitOn "\n").toArray
  let mut out := #[]
  let mut i := 0
  while h : i < ls.size do
    let l := ls[i]
    if (l.startsWith "LEAN_EXPORT " || l.startsWith "static ") && (l.splitOn "(").length > 1 &&
        !l.endsWith ";" then
      let head := (l.splitOn "(").headD ""
      let cname := (((head.splitOn " ").getLast?.getD "").dropWhile (· == '*')).toString
      let mut depth : Int := 0
      let mut opened := false
      let mut j := i
      while hj : j < ls.size do
        if opened && depth == 0 then break
        let line := ls[j]
        let open_ := occurrences line "{"; let close := occurrences line "}"
        depth := depth + open_ - close
        if open_ > 0 then opened := true
        j := j + 1
      let body := "\n".intercalate (ls.extract i j).toList
      let stripped? := prefixes.findSome? fun pre =>
        if cname.startsWith pre then some (cname.drop pre.length).toString else none
      if let some mangled := stripped? then
        let calls := callees body
        out := out.push {
          module, name := demangle mangled, lines := j - i
          allocs := occurrences body "lean_alloc_ctor(" + occurrences body "lean_alloc_closure(" +
            occurrences body "lean_box_usize(" + occurrences body "lean_box_uint64(" +
            occurrences body "lean_box_float("
          closureCalls := occurrences body "lean_apply_"
          generic := (calls.filter fun c =>
            (c.splitOn "_elam_").length > 1 && (c.splitOn "_at_").length == 1).length }
      i := max j (i + 1)
    else i := i + 1
  return out

/-- Every project function in the `.c` files under `dir`, a Lake `ir` directory. Extracts the
package symbol prefix from `dir/Bench/Ir.c` when present, falling back to `fallbackPrefixes`. -/
def irFunctions (dir : System.FilePath) : IO (Array CFun) := do
  let canary := dir / "Bench" / "Ir.c"
  let prefixes ← if ← canary.pathExists then
      match extractPrefix? (← IO.FS.readFile canary) with
      | some pre => pure [pre]
      | none => pure fallbackPrefixes
    else pure fallbackPrefixes
  let files ← dir.walkDir
  let mut out := #[]
  for f in files.qsort (·.toString < ·.toString) do
    if f.extension == some "c" then
      let module := ((f.toString.drop (dir.toString.length + 1)).dropEnd 2).toString
      out := out ++ cFunctions module (← IO.FS.readFile f) prefixes
  return out

end Bench
