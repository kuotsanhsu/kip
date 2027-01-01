module

public import C17.Impl.Automaton
public import C17.Impl.PPTokenBase

/-! # One automaton for preprocessing tokens (6.4)

Every kind but header names and the last (`Token.Word`), read together: no character is read again
because one kind did not match. That it reads exactly those words is proved in two halves that need
nothing of each other: `C17.Impl.TokenAutomaton.Sound`, what it reads is a word, and `….Complete`,
it reads every word. `….Lang` puts them together. -/

namespace Token

/-- The states. `idB`, `numB`, `chB` and `strB` have read a backslash; `done` has read a token that
nothing continues. -/
public
inductive State where
  | start | id | u | u8 | ul | idB | num | numE | numB | ch0 | ch | chB | str | strB | done | eqOnly
  | dot | dot2 | minus | plus | amp | pipe | pct | pctC | pctCP | lt | gt | hash | colon

/-- After the first character of a punctuator, other than `.`. -/
@[expose, inline]
public
def punctuatorStart (c : Char) : Step State :=
  if c = '(' ∨ c = ')' ∨ c = ';' ∨ c = ',' ∨ c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = '~' ∨ c = '?' then
    .to .done
  else if c = '=' ∨ c = '*' ∨ c = '/' ∨ c = '!' ∨ c = '^' then .to .eqOnly
  else if c = '-' then .to .minus
  else if c = '+' then .to .plus
  else if c = '&' then .to .amp
  else if c = '|' then .to .pipe
  else if c = '<' then .to .lt
  else if c = '>' then .to .gt
  else if c = '#' then .to .hash
  else if c = ':' then .to .colon
  else if c = '%' then .to .pct
  else .stop

@[expose, inline]
public
def idRest (c : Char) : Step State :=
  if Nondigit c ∨ Digit c then .to .id
  else if c = '\\' then .to .idB
  else .stop

@[expose, inline]
public
def numRest (c : Char) : Step State :=
  if Digit c ∨ c = '.' then .to .num
  else if ExponentChar c then .to .numE
  else if Nondigit c then .to .num
  else if c = '\\' then .to .numB
  else .stop

/-- After a backslash out of quotes: the rest of a universal character name, and back to `q`. -/
@[expose, inline]
public
def ucn (q : State) (c : Char) : Step State :=
  if c = 'u' then .past 4 q
  else if c = 'U' then .past 8 q
  else .stop

/-- After a backslash in quotes: the rest of an escape sequence, and back to `q`, which reads the
digits that may follow. -/
@[expose, inline]
public
def escape (q : State) (c : Char) : Step State :=
  if SimpleEscapeChar c ∨ OctalDigit c then .to q
  else if c = 'x' then .past 1 q
  else ucn q c

@[expose, inline]
public
def step : State → Char → Step State
  | .start => fun c =>
    if c = 'u' then .to .u
    else if c = 'U' ∨ c = 'L' then .to .ul
    else if Nondigit c then .to .id
    else if Digit c then .to .num
    else if c = '"' then .to .str
    else if c = '\'' then .to .ch0
    else if c = '\\' then .to .idB
    else if c = '.' then .to .dot
    else punctuatorStart c
  | .u => fun c =>
    if c = '8' then .to .u8
    else if c = '"' then .to .str
    else if c = '\'' then .to .ch0
    else idRest c
  | .u8 => fun c =>
    if c = '"' then .to .str
    else idRest c
  | .ul => fun c =>
    if c = '"' then .to .str
    else if c = '\'' then .to .ch0
    else idRest c
  | .numE => fun c =>
    if Sign c then .to .num
    else numRest c
  | .ch0 => fun c =>
    if CPlain c then .to .ch
    else if c = '\\' then .to .chB
    else .stop
  | .ch => fun c =>
    if CPlain c then .to .ch
    else if c = '\\' then .to .chB
    else if c = '\'' then .to .done
    else .stop
  | .str => fun c =>
    if SPlain c then .to .str
    else if c = '\\' then .to .strB
    else if c = '"' then .to .done
    else .stop
  | .id     => idRest
  | .num    => numRest
  | .idB    => ucn .id
  | .numB   => ucn .num
  | .chB    => escape .ch
  | .strB   => escape .str
  | .done   => fun _ => .stop
  | .eqOnly => fun c => if c = '=' then .to .done else .stop
  | .dot    => fun c => if Digit c then .to .num else if c = '.' then .to .dot2 else .stop
  | .dot2   => fun c => if c = '.' then .to .done else .stop
  | .minus  => fun c => if c = '>' ∨ c = '-' ∨ c = '=' then .to .done else .stop
  | .plus   => fun c => if c = '+' ∨ c = '=' then .to .done else .stop
  | .amp    => fun c => if c = '&' ∨ c = '=' then .to .done else .stop
  | .pipe   => fun c => if c = '|' ∨ c = '=' then .to .done else .stop
  | .pct    => fun c => if c = '=' ∨ c = '>' then .to .done else if c = ':' then .to .pctC else .stop
  | .pctC   => fun c => if c = '%' then .to .pctCP else .stop
  | .pctCP  => fun c => if c = ':' then .to .done else .stop
  | .lt     => fun c => if c = '<' then .to .eqOnly else if c = '=' ∨ c = ':' ∨ c = '%' then .to .done else .stop
  | .gt     => fun c => if c = '>' then .to .eqOnly else if c = '=' then .to .done else .stop
  | .hash   => fun c => if c = '#' then .to .done else .stop
  | .colon  => fun c => if c = '>' then .to .done else .stop

@[expose, inline]
public
def accept : State → Bool
  | .id | .u | .u8 | .ul | .num | .numE | .done | .eqOnly | .dot | .minus | .plus | .amp | .pipe
  | .pct | .pctC | .lt | .gt | .hash | .colon => true
  | _ => false

@[expose, inline]
public
def final : State → Bool | .done => true | _ => false

@[expose, inline]
public
def automaton : Automaton State where
  step
  digit := HexadecimalDigit
  accept
  final
  final_ok {q} h := match q, h with | .done, _ => ⟨rfl, fun _ => rfl⟩

/-- Where `w` leads from `q`. -/
public
abbrev read (q : State) (w : List Char) : Step State := w.foldl automaton.next (.to q)

end Token
