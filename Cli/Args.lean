module

/-! # Command lines, declared once

A command is declared as data: its name, its options, its positional arguments, the record they
fill in, and the prose that says what it does. Parsing and the help text are both derived from that
declaration, so they cannot disagree, and a `main` only routes a parsed record to the function that
does the work.

**Syntax**, for every command:
* `--NAME` sets a flag; `--NAME VALUE` or `--NAME=VALUE` gives an option its value.
* `-h` and `--help` before any `--` ask for the help text, whatever else the line holds; nothing
  else is read or done.
* `--` ends the options: every word after it is positional, even if it starts with `-`.
* Any other word is positional, a lone `-` included. A word that starts with `-` and is no declared
  option is an error, not a file name; `--` lets such a file be named.
* Options and positional arguments may come in any order; an option given twice keeps the last
  value.

A usage error is reported as `NAME: MESSAGE` and the usage line, on standard error, with exit
status 2; an error while the command runs, as `NAME: MESSAGE` with exit status 1. -/

public section

namespace Cli

/-- `n` with `d` decimals: `n / 10 ^ d`. -/
def decimal (n d : Nat) : String :=
  let f := toString (n % 10 ^ d)
  s!"{n / 10 ^ d}.{"".pushn '0' (d - f.length)}{f}"

def padLeft (s : String) (n : Nat) : String := "".pushn ' ' (n - s.length) ++ s
def padRight (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

variable {α : Type}

/-- One option of a command: a flag `--NAME`, or `--NAME VALUE` when `value?` names the value. -/
structure Opt (α : Type) where
  name : String
  /-- The value's name in the help text, as `BYTES`; `none` for a flag. -/
  value? : Option String := none
  help : String
  set : α → String → Except String α

/-- A flag: `--NAME` takes no value. -/
def Opt.flag (name help : String) (set : α → α) : Opt α :=
  { name, help, set := fun a _ => .ok $ set a }

/-- An option whose value is a natural number. -/
def Opt.nat (name value help : String) (set : α → Nat → α) : Opt α :=
  { name, value? := some value, help, set := fun a v =>
      match v.toNat? with
      | some n => .ok $ set a n
      | none => .error s!"--{name} needs a natural number, not '{v}'" }

/-- An option whose value is any word. -/
def Opt.text (name value help : String) (set : α → String → α) : Opt α :=
  { name, value? := some value, help, set := fun a v => .ok $ set a v }

/-- The positional arguments of a command: how many, and what each one sets. -/
structure Positionals (α : Type) where
  /-- The name of one argument in the help text, as `FILE`. -/
  value : String
  /-- The arguments as the usage line shows them, when they are of more than one kind and the
  names that `value`, `min` and `max` would give do not say so (`BIN [BIN] FILE`). -/
  usage? : Option String := none
  min : Nat := 0
  max : Option Nat := none
  help : String
  add : α → String → Except String α

/-- No positional arguments. -/
def Positionals.none : Positionals α :=
  { value := "", max := some 0, help := "", add := fun a _ => .ok a }

/-- A command: what its arguments fill in, starting from `init`, and what it does (`model`). -/
structure Command (α : Type) where
  name : String
  /-- One line: what the command is for. -/
  summary : String
  /-- What the command reads, prints and exits with: its specification, printed by `--help`. -/
  model : String
  init : α
  opts : List (Opt α) := []
  args : Positionals α := .none
  /-- Constraints between arguments, checked after all are read. -/
  check : α → Except String α := .ok

/-- What a command line asks for. -/
inductive Parsed (α : Type) where
  | help
  | run (a : α)

namespace Command

variable {α : Type} (c : Command α)

/-- The positional arguments as the usage line shows them: `FILE...`, `[FILE...]`, `BIN BIN`. -/
def argsUsage : String :=
  let a := c.args
  if let some u := a.usage? then u else
  match a.min, a.max with
  | _, some 0 => ""
  | 0, none => s!"[{a.value}...]"
  | m, none => " ".intercalate (List.replicate (m - 1) a.value) ++
      (if m > 1 then " " else "") ++ s!"{a.value}..."
  | m, some n =>
    " ".intercalate $ List.replicate m a.value ++ List.replicate (n - m) s!"[{a.value}]"

def optUsage (o : Opt α) : String :=
  match o.value? with
  | some v => s!"[--{o.name} {v}]"
  | none => s!"[--{o.name}]"

/-- `usage: NAME [--OPTION]... ARGS`, from the declaration. -/
def usage : String :=
  let parts := c.opts.map optUsage ++ (if c.argsUsage.isEmpty then [] else [c.argsUsage])
  s!"usage: {" ".intercalate $ c.name :: parts}"

/-- The help text: usage, summary, arguments, options, and the model. -/
def help : String :=
  let optName (o : Opt α) := match o.value? with
    | some v => s!"--{o.name} {v}"
    | none => s!"--{o.name}"
  let rows := (if c.args.max == some 0 then [] else [(c.argsUsage, c.args.help)]) ++
    c.opts.map (fun o => (optName o, o.help)) ++ [("-h, --help", "print this help and exit")]
  let width := rows.foldl (fun n (l, _) => max n l.length) 0 + 2
  let table := rows.map fun (l, r) => s!"  {padRight l width}{r}"
  "\n".intercalate $ [c.usage, "", c.summary, ""] ++ table ++ ["", c.model]

/-- The option named `name`, if declared. -/
def findOpt (name : String) : Option (Opt α) := c.opts.find? (·.name == name)

/-- Take `w` as the positional argument after `n` others. -/
def takePositional (a : α) (n : Nat) (w : String) : Except String α :=
  if c.args.max.any (n ≥ ·) then
    .error $ if c.args.max == some 0 then s!"takes no arguments, not '{w}'"
      else s!"expects at most {c.args.max.getD 0} {c.args.value}, not '{w}' too"
  else c.args.add a w

/-- Where the parse stands after some words: the record so far, the number of positionals, whether
`--` was read, and the option still waiting for its value. -/
structure State (α : Type) where
  a : α
  n : Nat := 0
  afterDashes : Bool := false
  pending : Option (Opt α) := none

/-- Read one word. `none`: help was asked for. -/
def step (st : State α) (w : String) : Except String (Option (State α)) :=
  match st.pending with
  | some o =>
    if w.startsWith "-" && w != "-" then .error s!"--{o.name} needs a value: {o.value?.getD ""}"
    else return some { st with a := ← o.set st.a w, pending := none }
  | none =>
    if st.afterDashes then
      return some { st with a := ← c.takePositional st.a st.n w, n := st.n + 1 }
    else if w == "--" then return some { st with afterDashes := true }
    else if w == "-h" || w == "--help" then return none
    else if w.startsWith "--" then
      let body := (w.drop 2).toString
      let (name, inline?) := match body.splitOn "=" with
        | name :: v :: rest => (name, some $ "=".intercalate $ v :: rest)
        | _ => (body, none)
      match c.findOpt name, inline? with
      | none, _ => .error s!"unknown option --{name}"
      | some o, none => match o.value? with
        | none => return some { st with a := ← o.set st.a "" }
        | some _ => return some { st with pending := some o }
      | some o, some v => match o.value? with
        | none => .error s!"--{name} takes no value"
        | some _ => return some { st with a := ← o.set st.a v }
    else if w.startsWith "-" && w != "-" then .error s!"unknown option {w}"
    else return some { st with a := ← c.takePositional st.a st.n w, n := st.n + 1 }

/-- Parse a command line (without the program name). -/
def parse (args : List String) : Except String (Parsed α) := do
  if (args.takeWhile (· != "--")).any fun w => w == "-h" || w == "--help" then return .help
  let some st ← args.foldlM (init := some { a := c.init }) fun st? w => match st? with
      | some st => c.step st w
      | none => pure none
    | return .help
  if let some o := st.pending then .error s!"--{o.name} needs a value: {o.value?.getD ""}"
  else if st.n < c.args.min then
    .error $ if c.args.usage?.isSome then s!"expects {c.argsUsage}"
      else if c.args.max == some c.args.min then s!"expects {c.args.min} {c.args.value}"
      else s!"expects at least {c.args.min} {c.args.value}"
  else .run <$> c.check st.a

/-- Parse `args`, validate into `β` with `validate`, and run `k`; print help or a usage error
instead when asked or when the arguments do not parse or validate. -/
def runWith {β : Type} (args : List String) (validate : α → Except String β)
    (k : β → IO UInt32) : IO UInt32 := do
  let res : Except String (Parsed β) :=
    c.parse args >>= fun
      | .help => .ok .help
      | .run a => .run <$> validate a
  match res with
  | .ok .help => IO.println c.help; return 0
  | .ok (.run b) =>
    try k b
    catch e => IO.eprintln s!"{c.name}: {e}"; return 1
  | .error e => IO.eprintln s!"{c.name}: {e}\n{c.usage}"; return 2

/-- Parse `args` and run `k` on the result; print help or a usage error instead when asked or when
the arguments do not parse. -/
def run (args : List String) (k : α → IO UInt32) : IO UInt32 :=
  c.runWith args .ok k

end Command

/-- A command with the function it runs, its record type hidden. -/
structure Sub where
  {α : Type}
  cmd : Command α
  run : α → IO UInt32

/-- A program of subcommands: `NAME SUBCOMMAND ARGUMENTS`. -/
structure Program where
  name : String
  summary : String
  subs : List Sub

namespace Program

variable (p : Program)

/-- The word that names `s` after the program's name: `gen` in `c17bench gen`. -/
def word (s : Sub) : String := (s.cmd.name.drop (p.name.length + 1)).toString

def usage : String := s!"usage: {p.name} ({" | ".intercalate $ p.subs.map p.word}) …"

/-- The program's help: its subcommands, one line each; `NAME SUBCOMMAND --help` says more. -/
def help : String :=
  let width := p.subs.foldl (fun n s => max n (p.word s).length) 0 + 2
  let rows := p.subs.map fun s => s!"  {padRight (p.word s) width}\
    {s.cmd.summary}"
  "\n".intercalate $ [p.usage, "", p.summary, ""] ++ rows ++
    ["", s!"`{p.name} COMMAND --help` describes a command."]

/-- Route `SUBCOMMAND ARGUMENTS` to the subcommand's function. With no subcommand, the help goes to
standard error and the exit status is 2; asked for, it goes to standard output with status 0. -/
def run (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.eprintln p.help; return 2
  | "-h" :: _ | "--help" :: _ => IO.println p.help; return 0
  | w :: rest =>
    match p.subs.find? (p.word · == w) with
    | some s => s.cmd.run rest s.run
    | none => IO.eprintln s!"{p.name}: unknown command '{w}'\n{p.usage}"; return 2

end Program

end Cli

end
