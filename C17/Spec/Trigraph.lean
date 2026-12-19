module

/-! # Trigraph sequences (5.2.1.1)

**5.2.1.1p1**: before any other processing takes place, each occurrence of one of nine trigraph
sequences is replaced with the corresponding single character; no other `?` changes.

The specification, `trigraphs`, works on lists of characters. The implementation, `Trigraphs ρ`,
reads any stream of characters with its trigraph sequences replaced; at runtime it is the inner
stream itself, and an ordinary character costs one comparison with `?`. Its positions are the inner
stream's, so a position after replacement still says where it is in the file.

* **DD 5.1.1.2p1, phase 1; 5.2.1.1p1** `Behavior.trigraphOrder`: phase 1 lists the mapping of
  multibyte characters before the replacement of trigraph sequences, while 5.2.1.1p1 puts the
  replacement before any other processing. Here trigraphs are replaced in decoded characters. For
  UTF-8 the order makes no difference: trigraph sequences and their replacements are ASCII, and
  no byte of a multibyte character is. -/

/-- §5.2.1.1p1  *trigraph sequences*:
```text
??=  #      ??)  ]      ??!  |
??(  [      ??'  ^      ??>  }
??/  \      ??<  {      ??-  ~
```
`trigraph? c` is the character for which `??c` stands.
-/
@[expose]
public
def trigraph? : Char → Option Char
  | '=' => '#'  | ')'  => ']' | '!' => '|'
  | '(' => '['  | '\'' => '^' | '>' => '}'
  | '/' => '\\' | '<'  => '{' | '-' => '~'
  | _ => none

/-- §5.2.1.1p1  *trigraph replacement*:
each occurrence of one of the trigraph sequences is replaced with the corresponding single
character. Each `?` that does not begin one of the trigraphs is not changed.

No trigraph sequence ends in `?`, so two never overlap, and replacing them from the left replaces
them all.
-/
@[expose]
public
def trigraphs : List Char → List Char
  | '?' :: r@('?' :: c :: w) =>
    match trigraph? c with
    | some d => d :: trigraphs w
    | none => '?' :: trigraphs r
  | c :: w => c :: trigraphs w
  | [] => []
