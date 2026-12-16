import Cli.Scan

/-! # Examples: the command line of `c17scan`

What `c17scan`'s arguments mean (`C17Scan.command`, `Cli.Command.parse`) and what it prints
(`C17Scan.summaryLine`, `behaviorLine`, `errorLine`), checked on examples. -/

open C17Scan

/-- The invocation a command line parses to (`none` for help), or the error. -/
def parsed (args : List String) : Option Invocation ⊕ String :=
  match command.parse args with
  | .ok .help => .inl none
  | .ok (.run i) => .inl (some i)
  | .error e => .inr e

-- Options and files in any order; the files in order.
#guard parsed ["a.c", "--dump", "b.c"] ==
  .inl (some { dump := true, files := #["a.c", "b.c"] })
-- `--` ends the options: a file may start with `-`. A lone `-` is a file.
#guard parsed ["--", "--dump", "-"] == .inl (some { files := #["--dump", "-"] })
#guard parsed ["-"] == .inl (some { files := #["-"] })
-- Help, wherever it is asked for; nothing else is read.
#guard parsed ["a.c", "--frob", "-h"] == .inl none
#guard parsed ["--", "-h"] == .inl (some { files := #["-h"] })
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
#guard behaviorLine 1 7 .quoteOther == "  1:7: Behavior.quoteOther (6.4p3)"
#guard errorLine "b.c" (.malformed 0 3) == "b.c:0: invalid UTF-8 at byte 3"
