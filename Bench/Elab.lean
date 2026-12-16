/-! # Where elaboration goes, by declaration and by step

Lean's `trace.profiler` reports each command as a tree: the command, the elaboration steps in it
(a tactic, or a term against its expected type), the kernel's check, the compiler, and the meta
operations under them, each with its time, keeping the nodes that took at least a threshold. With
`--json`, each tree comes with the command's position. This module reads those trees back:

* a command's time is its root's, and its declaration is named from the source at its position;
* a step's own time is its time less that of the steps, kernel checks and compilations nested in
  it; the meta operations under a step are its own time, so a `simp` that spends its time in
  `whnf` is still the `simp`'s time;
* a step is placed on the first line of the command whose text starts as the step's does.

The tree is printed by the elaborator's pretty printer, so a step's text may not be the source's,
and a step that cannot be placed is put at its command's line, marked `~`. -/

namespace Bench.Elab

/-- A node of a trace tree. -/
structure Node where
  cls : String
  ms : Float
  /-- The first lines of the node's text. -/
  text : String
  depth : Nat
  deriving Inhabited

/-! ## Strings, as lists of characters -/

def ofList (cs : List Char) : String := String.ofList cs

/-- `s` without white space at either end. -/
def trim (s : String) : String :=
  ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- `s` with each run of white space one space, and none at either end. -/
def squash (s : String) : String :=
  let (ws, w) := s.toList.foldl (init := (#[], [])) fun (ws, w) c =>
    if c.isWhitespace then (if w.isEmpty then (ws, w) else (ws.push (ofList w.reverse), []))
    else (ws, c :: w)
  " ".intercalate (if w.isEmpty then ws else ws.push (ofList w.reverse)).toList

/-- `[Cls] [secs] ✅️ text` at an indentation of two spaces a level, if `line` is a node. -/
def header? (line : String) : Option Node := do
  let cs := line.toList
  let indent := (cs.takeWhile (· == ' ')).length
  let cs := cs.drop indent
  guard (cs.head? == some '[')
  let cls := (cs.drop 1).takeWhile fun c => c.isAlphanum || c == '.' || c == '_'
  let cs := cs.drop (cls.length + 1)
  guard (cls.length > 0 && cs.take 3 == "] [".toList)
  let secs := (cs.drop 3).takeWhile fun c => c.isDigit || c == '.'
  let cs := cs.drop (3 + secs.length)
  guard (secs.length > 0 && cs.take 2 == "] ".toList)
  let cs := cs.drop 2
  -- the mark: ✅️, ❌️ or 💥️, each a symbol and a variation selector
  let text := match cs with
    | c :: _ => if c.toNat ≥ 0x80 then (cs.dropWhile (· != ' ')).drop 1 else cs
    | [] => []
  let int := secs.takeWhile Char.isDigit
  let frac := (secs.drop (int.length + 1))
  let num (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  let ms := ((num int).toFloat + (num frac).toFloat / (10 : Float) ^ frac.length.toFloat) * 1000
  return { cls := ofList cls, ms, text := ofList text, depth := indent / 2 }

#guard (header? "    [Elab.step] [0.036890] ✅️ simp only [step]").map (·.text) ==
  some "simp only [step]"
#guard (header? "    [Elab.step] [0.036890] ✅️ simp").map (·.depth) == some 2
#guard (header? "[Kernel] [1.5] ❌️ x").map (·.ms) == some 1500
#guard (header? "  [c] ∈ ws").isNone

/-- The nodes of a tree, from its text; a node's text keeps its first four lines. -/
def nodes (data : String) : Array Node := Id.run do
  let mut ns : Array Node := #[]
  let mut more := 0
  for line in data.splitOn "\n" do
    match header? line with
    | some n => ns := ns.push n; more := 3
    | none =>
      if more > 0 && !ns.isEmpty then
        ns := ns.modify (ns.size - 1) fun n => { n with text := n.text ++ "\n" ++ trim line }
        more := more - 1
  return ns

/-- Nodes that own their time: commands, steps, kernel checks, compilations, a definition's
processing, deriving handlers and reserved names (equation lemmas made on demand). The rest (meta
operations, the parts of a step, a tactic's own trace) count as the time of the node they are in. -/
def owns (cls : String) : Bool :=
  ["Elab.command", "Elab.step", "Kernel", "Elab.def.processPreDef", "Elab.Deriving",
   "ReservedNameAction"].contains cls || cls.startsWith "Compiler"

/-- Each node's own time: its time less that of the owning nodes nearest under it. Nodes that
do not own their time get 0. -/
def ownTimes (ns : Array Node) : Array Float := Id.run do
  -- the root owns its time, whatever it is
  let owner (n : Node) := owns n.cls || n.depth == 0
  let mut own := ns.map fun n => if owner n then n.ms else 0
  -- the stack of open nodes, by depth
  let mut stack : Array Nat := #[]
  for h : i in [0:ns.size] do
    let n := ns[i]
    while stack.size > n.depth do stack := stack.pop
    if owner n then
      -- the nearest owning ancestor gives up this node's time
      match stack.reverse.find? fun j => owner ns[j]! with
      | some j => own := own.modify j (· - n.ms)
      | none => pure ()
    stack := stack.push i
  return own

/-! ## The JSON lines of `lean --json` -/

/-- The JSON string that `cs` starts (after its quote), decoded, and what follows it. -/
partial def jsonString : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '"' :: rest, acc => (acc.reverse, rest)
  | '\\' :: e :: rest, acc =>
    match e with
    | 'n' => jsonString rest ('\n' :: acc)
    | 't' => jsonString rest ('\t' :: acc)
    | 'r' => jsonString rest acc
    | 'u' =>
      let v := (rest.take 4).foldl (fun n c =>
        n * 16 + if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) 0
      jsonString (rest.drop 4) (Char.ofNat v :: acc)
    | c => jsonString rest (c :: acc)
  | c :: rest, acc => jsonString rest (c :: acc)

/-- What follows the first `pat` in `s`. -/
def after? (s pat : String) : Option String :=
  match s.splitOn pat with
  | _ :: r :: rs => some (pat.intercalate (r :: rs))
  | _ => none

/-- The number that starts `s`. -/
def natPrefix? (s : String) : Option Nat :=
  let ds := s.toList.takeWhile Char.isDigit
  if ds.isEmpty then none else some (ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

/-- A message: its text, its start line, its end line and its severity. -/
def message? (line : String) : Option (String × Nat × Nat × String) := do
  let rest ← after? line "\"data\":\""
  let (data, tail) := jsonString rest.toList []
  let tail := ofList tail
  let l ← (after? tail "\"pos\":" >>= (after? · "\"line\":")) >>= natPrefix?
  let e := ((after? tail "\"endPos\":" >>= (after? · "\"line\":")) >>= natPrefix?).getD l
  let sev := ((after? tail "\"severity\":\"").getD "").toList.takeWhile (· != '"')
  return (ofList data, l, e, ofList sev)

#guard message? "{\"caption\":\"\",\"data\":\"a\\\"b\\n\",\"endPos\":{\"column\":3,\"line\":9},\
  \"pos\":{\"column\":0,\"line\":7},\"severity\":\"information\"}" ==
  some ("a\"b\n", 7, 9, "information")

/-! ## Names and places in the source -/

/-- The namespace at each line of `lines`, from `namespace`, `section`, `mutual` and `end`. -/
def namespaces (lines : Array String) : Array String := Id.run do
  let mut stack : Array String := #[]
  let mut out : Array String := #[]
  for line in lines do
    out := out.push (".".intercalate (stack.filter (· != "")).toList)
    let ws := (line.splitOn " ").filter (· != "")
    let ws := ws.dropWhile fun w => w.startsWith "@[" || w == "public" || w == "noncomputable" ||
      w == "private"
    match ws with
    | "namespace" :: n :: _ => stack := stack.push n
    | "section" :: _ | ["mutual"] => stack := stack.push ""
    | "end" :: _ => stack := stack.pop
    | _ => pure ()
  return out

def keywords : List String :=
  ["def", "theorem", "lemma", "abbrev", "instance", "structure", "inductive", "class", "example",
   "opaque", "axiom"]

def modifiers : List String :=
  ["private", "protected", "public", "noncomputable", "partial", "unsafe", "nonrec", "meta"]

/-- What the command at line `l` (from 1) declares, named in its namespace. -/
def declName (lines ns : Array String) (l e : Nat) : String := Id.run do
  let mut inDoc := false
  for k in [l - 1:min e lines.size] do
    let mut t := trim lines[k]!
    if inDoc then
      match after? t "-/" with
      | some r => inDoc := false; t := trim r
      | none => continue
    if t.startsWith "/-" then
      match after? t "-/" with
      | some r => t := trim r
      | none => inDoc := true; continue
    -- attributes, which may close on this line
    while t.startsWith "@[" do
      t := trim ((after? t "]").getD "")
    -- `open … in` and `set_option … in` before the declaration
    if t.isEmpty || ((t.startsWith "open " || t.startsWith "set_option ") && t.endsWith " in") then
      continue
    let ws := ((t.splitOn " ").filter (· != "")).dropWhile (modifiers.contains ·)
    match ws with
    | kw :: rest =>
      if keywords.contains kw then
        let anonymous := match rest with
          | n :: _ => "({[⦃:".toList.contains (n.toList.headD ' ')
          | [] => true
        if anonymous then return ofList (t.toList.take 50)
        let pre := ns[k]!
        return if pre.isEmpty then rest.head! else pre ++ "." ++ rest.head!
      return ofList (t.toList.take 50)
    | [] => continue
  return "?"

#guard declName #["/-- A doc", "  on two lines. -/", "@[simp] private theorem foo {a} : a = a"]
  #["", "", "N"] 1 3 == "N.foo"
#guard declName #["instance : Inhabited X := ⟨x⟩"] #[""] 1 1 == "instance : Inhabited X := ⟨x⟩"
#guard declName #["open A in", "theorem b : c"] #["", "N"] 1 2 == "N.b"
#guard declName #["#guard f 1 == 2"] #[""] 1 1 == "#guard f 1 == 2"
#guard namespaces #["namespace A.B", "section", "x", "end", "end A.B", "y"] ==
  #["", "A.B", "A.B", "A.B", "A.B", ""]
#guard squash "  a \t b  " == "a b"

/-- The source text a step starts with: a term's first line, or a tactic's. -/
def stepKey (text : String) : String :=
  let t := if text.startsWith "expected type:" then (after? text ", term\n").getD "" else text
  ofList ((squash ((t.splitOn "\n").headD "")).toList.take 24)

#guard stepKey "expected type: a = b, term\n  rfl" == "rfl"
#guard stepKey "simp only [foo,   bar, baz, quux, quuz] at h" == "simp only [foo, bar, baz"

/-! ## Reports -/

/-- A step: its own time, its time, its file and line, whether the line was found, its declaration,
its class and the first line of its text. -/
structure Step where
  own : Float
  ms : Float
  file : String
  line : Nat
  found : Bool
  decl : String
  cls : String
  text : String

/-- A command: its time, its kernel time, its file, first and last lines, and declaration. -/
structure Decl where
  ms : Float
  kernel : Float
  file : String
  line : Nat
  last : Nat
  decl : String
  deriving Inhabited

/-- The commands and steps of `file`, from the output of `lean --json` with the profiler's trace. -/
def read (file : String) (src : String) (out : String) : Array Decl × Array Step × Array String :=
  Id.run do
  let lines := (src.splitOn "\n").toArray
  let ns := namespaces lines
  let mut decls : Array Decl := #[]
  let mut steps : Array Step := #[]
  let mut errors : Array String := #[]
  for line in out.splitOn "\n" do
    let some (data, l, e, sev) := message? line | continue
    if sev == "error" then
      errors := errors.push s!"{file}:{l}: {ofList (data.toList.take 200)}"
      continue
    let tree := nodes data
    if tree.isEmpty then continue
    let command := tree[0]!.cls == "Elab.command"
    -- a tree that is not a command's, as a constant realized on demand (`f.induct`, equation
    -- lemmas) is reported apart, at the place that asked for it: it is that command's
    let decl := if command then declName lines ns l e else
      ((decls.filter fun d => d.line ≤ l && l ≤ d.last).back?.map (·.decl)).getD
        (declName lines ns l e)
    if command then
      let kernel := tree.foldl (fun t n => if n.cls == "Kernel" then t + n.ms else t) 0
      -- a command that expands to another (`theorem A.b` to one in `namespace A`, `open A in`)
      -- reports both, ending at the same place: keep the larger, at the first line
      match decls.findIdx? (fun d => d.last == e) with
      | some i =>
        decls := decls.modify i fun d =>
          { d with ms := max d.ms tree[0]!.ms, kernel := max d.kernel kernel,
                   line := min d.line l, decl := if l < d.line then decl else d.decl }
      | none => decls := decls.push { ms := tree[0]!.ms, kernel, file, line := l, last := e, decl }
    let own := ownTimes tree
    let mut next : Nat := l
    for i in [if command then 1 else 0:tree.size] do
      let n := tree[i]!
      -- a step that only wraps another (a macro's expansion) owns next to nothing
      if own[i]! < 0.5 || !(owns n.cls || n.depth == 0) then continue
      -- a kernel check, compilation or definition's processing is the whole command's
      let key := if n.cls == "Elab.step" then stepKey n.text else ""
      -- from where the last step was found, then from the command's start
      let order := (List.range (e + 1 - next)).map (next + ·) ++ (List.range (next - l)).map (l + ·)
      let found := if key.isEmpty then none else
        order.find? fun j => (squash (lines[j - 1]?.getD "")).contains key
      next := match found with | some j => j + 1 | none => next
      let first := if n.text.startsWith "expected type:" then "term: " ++ stepKey n.text
        else ofList (((n.text.splitOn "\n").headD "").toList.take 90)
      steps := steps.push
        { own := own[i]!, ms := n.ms, file, line := found.getD l,
          found := found.isSome || n.cls != "Elab.step", decl, cls := n.cls, text := first }
  return (decls, steps, errors)

end Bench.Elab
