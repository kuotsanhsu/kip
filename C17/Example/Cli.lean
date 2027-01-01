import C17.Proof.Lines
import Cli.Scan

/-! # Examples: the command line of `c17scan`

What `c17scan`'s arguments mean (`C17Scan.command`, `C17Scan.parse`, `Cli.Command.parse`) and what
it prints (`C17Scan.summaryLine`, `lexemeLine`, `behaviorLine`, `errorLine`), checked on examples. -/

open C17Scan

/-- The validated action a command line parses to (`none` for help), or the error. -/
def parsed (args : List String) : Option Action ⊕ String :=
  match C17Scan.parse args with
  | .ok .help => .inl none
  | .ok (.run a) => .inl (some a)
  | .error e => .inr e

private
def mkAction (mode : Mode) (files : Array String) (h : 0 < files.size := by decide) : Action :=
  { mode, files := ⟨files, h⟩ }

-- Options and files in any order; the files in order.
#guard parsed ["a.c", "--dump", "b.c"] ==
  .inl (some $ mkAction (.scan true false false) #["a.c", "b.c"])
-- `--` ends the options: a file may start with `-`. A lone `-` is a file.
#guard parsed ["--", "--dump", "-"] ==
  .inl (some $ mkAction (.scan false false false) #["--dump", "-"])
#guard parsed ["-"] ==
  .inl (some $ mkAction (.scan false false false) #["-"])
-- `--validate-only` selects the validate mode.
#guard parsed ["--validate-only", "a.c"] ==
  .inl (some $ mkAction .validate #["a.c"])
-- Help, wherever it is asked for; nothing else is read.
#guard parsed ["a.c", "--frob", "-h"] == .inl none
#guard parsed ["--", "-h"] ==
  .inl (some $ mkAction (.scan false false false) #["-h"])
-- Usage errors.
#guard parsed [] == .inr "expects at least 1 FILE"
#guard parsed ["--dumb", "a.c"] == .inr "unknown option --dumb"
#guard parsed ["-x", "a.c"] == .inr "unknown option -x"
#guard parsed ["--dump=yes", "a.c"] == .inr "--dump takes no value"
#guard parsed ["--validate-only", "--model", "a.c"] ==
  .inr "--validate-only takes no --dump, --model or --time"

-- The usage line is derived from the declaration.
#guard command.usage == "usage: c17scan [--dump] [--model] [--time] [--validate-only] FILE..."

-- What is printed.
#guard summaryLine "a.c" 9 { lines := 2, tokens := 4, spaces := 3 } none ==
  "a.c: 9 bytes, 2 lines, 4 preprocessing tokens, 0 comments, 3 white-space runs"
#guard summaryLine "a.c" 9 {} (some 12) ==
  "a.c: 9 bytes, 0 lines, 0 preprocessing tokens, 0 comments, 0 white-space runs, 12 ms"
#guard lexemeLine 1 7 5 .ppToken "\"a\"" == "1:7 5 pp-token \"\\\"a\\\"\""
#guard behaviorLine 1 7 .quoteOther == "  1:7: Behavior.quoteOther (6.4p3)"
#guard errorLine "b.c" (.malformed 0 3) == "b.c:0: invalid UTF-8 at byte 3"

/-! ## The lines of a dump

Proved for every lawful monad, which `IO` is, though core has no instance. -/

instance {ε σ : Type} : LawfulMonad (EST ε σ) := .mk'
  (id_map := fun x => funext fun s => by
    change (match x s with | .ok a s => .ok a s | .error e s => .error e s) = x s
    cases x s <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => funext fun s => by
    change (match (match x s with | .ok a s => f a s | .error e s => .error e s) with
        | .ok b s => g b s | .error e s => .error e s) =
      match x s with
      | .ok a s => (match f a s with | .ok b s => g b s | .error e s => .error e s)
      | .error e s => .error e s
    cases x s <;> rfl)

/-- `--dump` prints each piece with the number of new-line bytes before it. -/
theorem dump_line (s : Utf8.Source) (model : Bool) :
    (s.phase3 model $ FiniteStream.Phase3.withLine s.bytes dumpEvent).run' {} =
      s.phase3 model fun e => dumpEvent e.start.line e :=
  have : LawfulMonad IO := inferInstanceAs (LawfulMonad (EST IO.Error IO.RealWorld))
  s.phase3_withLine dumpEvent model
