module

public import C17.Impl.Automaton
public import C17.Impl.PPTokenBase

/-! # One automaton for preprocessing tokens (6.4)

Every kind but header names and the last (`Token.Word`), read together: no character is read again
because one kind did not match. That it reads exactly those words is proved in two halves that need
nothing of each other: `C17.Impl.TokenAutomaton.Sound`, what it reads is a word, and `….Complete`,
it reads every word. `….Lang` puts them together. -/

namespace Token

/-- The states. `idB`, `numB`, `chB` and `strB` have read a backslash, `chX` and `strX` an `x` after
it; `idU4` lacks four hexadecimal digits of a universal character name; `done` has read a token that
nothing continues. -/
public
inductive State where
  | start | id | u | u8 | ul | idB | num | numE | numB | ch0 | ch | chB | chX | str | strB
  | strX | idU1 | idU2 | idU3 | idU4 | idU5 | idU6 | idU7 | idU8 | numU1 | numU2 | numU3 | numU4
  | numU5 | numU6 | numU7 | numU8 | chU1 | chU2 | chU3 | chU4 | chU5 | chU6 | chU7 | chU8
  | strU1 | strU2 | strU3 | strU4 | strU5 | strU6 | strU7 | strU8 | done | eqOnly | dot | dot2
  | minus | plus | amp | pipe | pct | pctC | pctCP | lt | gt | hash | colon
  deriving DecidableEq

/-- After the first character of a punctuator, other than `.`. -/
@[expose, inline]
public
def punctuatorStart (c : Char) : Option State :=
  if c = '(' ∨ c = ')' ∨ c = ';' ∨ c = ',' ∨ c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = '~' ∨ c = '?' then
    some .done
  else if c = '=' ∨ c = '*' ∨ c = '/' ∨ c = '!' ∨ c = '^' then some .eqOnly
  else if c = '-' then some .minus
  else if c = '+' then some .plus
  else if c = '&' then some .amp
  else if c = '|' then some .pipe
  else if c = '<' then some .lt
  else if c = '>' then some .gt
  else if c = '#' then some .hash
  else if c = ':' then some .colon
  else if c = '%' then some .pct
  else none

@[expose, inline]
public
def idRest (c : Char) : Option State :=
  if Nondigit c ∨ Digit c then some .id
  else if c = '\\' then some .idB
  else none

@[expose, inline]
public
def numRest (c : Char) : Option State :=
  if Digit c ∨ c = '.' then some .num
  else if ExponentChar c then some .numE
  else if Nondigit c then some .num
  else if c = '\\' then some .numB
  else none

/-- After a backslash in quotes: back to `q`, or on to a hexadecimal escape sequence or a universal
character name. -/
@[expose, inline]
public
def escape (q x u₄ U₈ : State) (c : Char) : Option State :=
  if SimpleEscapeChar c ∨ OctalDigit c then some q
  else if c = 'x' then some x
  else if c = 'u' then some u₄
  else if c = 'U' then some U₈
  else none

/-- After a backslash out of quotes: on to a universal character name. -/
@[expose, inline]
public
def ucn (u₄ U₈ : State) (c : Char) : Option State :=
  if c = 'u' then some u₄
  else if c = 'U' then some U₈
  else none

@[expose, inline]
public
def hex (q : State) (c : Char) : Option State := if HexadecimalDigit c then some q else none

@[expose, inline]
public
def step : State → Char → Option State
  | .start => fun c =>
    if c = 'u' then some .u
    else if c = 'U' ∨ c = 'L' then some .ul
    else if Nondigit c then some .id
    else if Digit c then some .num
    else if c = '"' then some .str
    else if c = '\'' then some .ch0
    else if c = '\\' then some .idB
    else if c = '.' then some .dot
    else punctuatorStart c
  | .u => fun c =>
    if c = '8' then some .u8
    else if c = '"' then some .str
    else if c = '\'' then some .ch0
    else idRest c
  | .u8 => fun c =>
    if c = '"' then some .str
    else idRest c
  | .ul => fun c =>
    if c = '"' then some .str
    else if c = '\'' then some .ch0
    else idRest c
  | .numE => fun c =>
    if Sign c then some .num
    else numRest c
  | .ch0 => fun c =>
    if CPlain c then some .ch
    else if c = '\\' then some .chB
    else none
  | .ch => fun c =>
    if CPlain c then some .ch
    else if c = '\\' then some .chB
    else if c = '\'' then some .done
    else none
  | .str => fun c =>
    if SPlain c then some .str
    else if c = '\\' then some .strB
    else if c = '"' then some .done
    else none
  | .id     => idRest
  | .num    => numRest
  | .idB    => ucn .idU4 .idU8
  | .numB   => ucn .numU4 .numU8
  | .chB    => escape .ch .chX .chU4 .chU8
  | .strB   => escape .str .strX .strU4 .strU8
  | .chX    => hex .ch
  | .strX   => hex .str
  | .idU1   => hex .id
  | .idU2   => hex .idU1
  | .idU3   => hex .idU2
  | .idU4   => hex .idU3
  | .idU5   => hex .idU4
  | .idU6   => hex .idU5
  | .idU7   => hex .idU6
  | .idU8   => hex .idU7
  | .numU1  => hex .num
  | .numU2  => hex .numU1
  | .numU3  => hex .numU2
  | .numU4  => hex .numU3
  | .numU5  => hex .numU4
  | .numU6  => hex .numU5
  | .numU7  => hex .numU6
  | .numU8  => hex .numU7
  | .chU1   => hex .ch
  | .chU2   => hex .chU1
  | .chU3   => hex .chU2
  | .chU4   => hex .chU3
  | .chU5   => hex .chU4
  | .chU6   => hex .chU5
  | .chU7   => hex .chU6
  | .chU8   => hex .chU7
  | .strU1  => hex .str
  | .strU2  => hex .strU1
  | .strU3  => hex .strU2
  | .strU4  => hex .strU3
  | .strU5  => hex .strU4
  | .strU6  => hex .strU5
  | .strU7  => hex .strU6
  | .strU8  => hex .strU7
  | .done   => fun _ => none
  | .eqOnly => fun c => if c = '=' then some .done else none
  | .dot    => fun c => if Digit c then some .num else if c = '.' then some .dot2 else none
  | .dot2   => fun c => if c = '.' then some .done else none
  | .minus  => fun c => if c = '>' ∨ c = '-' ∨ c = '=' then some .done else none
  | .plus   => fun c => if c = '+' ∨ c = '=' then some .done else none
  | .amp    => fun c => if c = '&' ∨ c = '=' then some .done else none
  | .pipe   => fun c => if c = '|' ∨ c = '=' then some .done else none
  | .pct    => fun c => if c = '=' ∨ c = '>' then some .done else if c = ':' then some .pctC else none
  | .pctC   => fun c => if c = '%' then some .pctCP else none
  | .pctCP  => fun c => if c = ':' then some .done else none
  | .lt     => fun c => if c = '<' then some .eqOnly else if c = '=' ∨ c = ':' ∨ c = '%' then some .done else none
  | .gt     => fun c => if c = '>' then some .eqOnly else if c = '=' then some .done else none
  | .hash   => fun c => if c = '#' then some .done else none
  | .colon  => fun c => if c = '>' then some .done else none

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
  accept
  final
  final_ok {q} h := match q, h with | .done, _ => ⟨rfl, fun _ => rfl⟩

end Token
