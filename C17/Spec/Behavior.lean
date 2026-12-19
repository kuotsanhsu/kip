module

/-! # Behaviors left open by the standard

The standard leaves some behavior undefined (3.4.3), implementation-defined (3.4.1),
locale-specific (3.4.2) or unspecified (3.4.4), and requires only a diagnostic for a constraint
violation (5.1.1.3). This catalog lists those that bear on translation phases 1–3 (5.1.1.2) and the
lexical elements (6.4), each with its section and paragraph, and with what this formalization does.
It also lists what the formalization deduces where the text is silent or ambiguous. Each entry is
cited by name where the code meets it, after a tag that gives its kind:

* **UB**: undefined (3.4.3; also a violated "shall" outside a constraint, 4p2, Annex J.2).
* **ID**: implementation-defined (3.4.1, Annex J.3), with this implementation's choice.
* **LS**: locale-specific (3.4.2, Annex J.4).
* **US**: unspecified (3.4.4, Annex J.1). Annex J.1 has no entry for phases 1–3.
* **CV**: a constraint (3.8); a violation needs a diagnostic (5.1.1.3).
* **DD**: deduced: not stated by the text, but read from it here.

Left to later phases, so not listed: the significance of identifier characters (6.4.2.1p5–6,
J.3.3, J.2), keywords used as other tokens (6.4.1p2, J.2), `__func__` (6.4.2.2, J.2), the values
of character constants and string literals (6.4.4.4p2, p10–11, 6.4.5p5–6, J.3.4), whether string
literals share storage (6.4.5p7, J.1), and how header names map to sources (6.4.7p2, J.3.11). -/

/-- How the standard leaves a behavior open. -/
public
inductive Behavior.Kind where
  | undefined
  | implementationDefined
  | localeSpecific
  | unspecified
  | constraint
  | deduced
  deriving DecidableEq, Repr

/-- A behavior of translation phases 1–3 left open by the standard, or deduced from it. -/
public
inductive Behavior where
  /-- **ID 5.1.1.2p1, phase 1** (J.3.2): the mapping of physical source characters to the source
  character set, and of end-of-line indicators to new-line characters. Here: a source file is
  UTF-8 (`Utf8.Source`), each Unicode scalar value one source character; ill-formed UTF-8 stops
  translation at the first byte that starts no character (`Utf8.validate`), with nothing replaced
  or skipped. A byte order mark is a character like any other, and end-of-line indicators are
  `\n` alone (`\r` is a character of its own). `c17scan --bytes` reads each byte as one
  character instead. -/
  | sourceCharacters
  /-- **DD 5.1.1.2p1, phase 1; 5.2.1.1p1**: phase 1 lists the mapping of multibyte characters
  before the replacement of trigraph sequences, while 5.2.1.1p1 puts the replacement "before any
  other processing". Here trigraphs are replaced in decoded characters (`Trigraphs`). For UTF-8 the
  order makes no difference: trigraph sequences and their replacements are ASCII, and no byte of a
  multibyte character is. -/
  | trigraphOrder
  /-- **LS 5.2.1p1** (J.4): the members of the source character set beyond the basic character set.
  Here: every `Char` outside the basic character set. -/
  | extendedCharacters
  /-- **UB 5.1.1.2p1, phase 2; 4p2** (J.2): a nonempty source file that does not end in a new-line,
  or ends in one right after a backslash. `c17scan` reports it from the last bytes (`??/` counts
  as a backslash); a line comment may end at the end of the input. -/
  | sourceFileEnd
  /-- **UB 5.1.1.2p1, phase 3; 4p2** (J.2): a source file that ends in a partial comment. Here: a
  `/*` with no `*/` after it is a partial comment that runs to the end of the input. -/
  | partialComment
  /-- **UB 5.1.1.2p1, phase 3; 4p2** (J.2): a source file that ends in a partial preprocessing
  token. **DD** Only a character constant or string literal can be partial; its unmatched `'` or
  `"` is then a preprocessing token of the last kind, so this is always also `quoteOther`. -/
  | partialToken
  /-- **ID 5.1.1.2p1, phase 3** (J.3.1): whether each nonempty sequence of white-space characters
  other than new-line is kept or replaced by one space. Here: kept, with its position and length. -/
  | whiteSpaceRetained
  /-- **DD 5.1.1.2p1, phase 3; 6.4p3**: which white-space characters make one sequence. Here: as
  many as follow one another, new-lines included (the line counter tells how many there were);
  comments are lexemes of their own, though phase 3 replaces each by one space. -/
  | whiteSpaceRuns
  /-- **DD 5.1.1.2p1, phase 3; 6.10p2**: new-lines within a block comment are counted by the line
  counter, but they are no new-lines for phase 4: the comment becomes one space, so a `#` after
  it does not start a line. -/
  | commentNewLines
  /-- **DD 6.10.4p2**: a line number is one more than the new-lines read or introduced in phase 1.
  Here: lines count from 0. `c17scan` counts physical lines, from the new-line bytes before a
  lexeme's byte offset (`LineCounter`), so spliced lines still count; `Loc` counts the logical
  new-lines of its own input, which over phase 2's output misses the spliced ones. -/
  | lineCounter
  /-- **UB 5.2.1p3** (J.2): a character outside the basic source character set, outside an
  identifier, character constant, string literal, header name, comment, or preprocessing token
  never converted to a token. Here: such a character outside those is a preprocessing token of the
  last kind; the behavior is undefined once phase 7 converts it (where 6.4p2 also asks for a
  diagnostic). -/
  | nonBasicCharacter
  /-- **DD 6.4p1, 6.4p3**: "each non-white-space character that cannot be one of the above". Here:
  a character `c` such that the word `[c]` is of no other kind. With longest match, that is also
  a character that starts no other token. -/
  | otherCategory
  /-- **UB 6.4p3** (J.2): a `'` or `"` that is a preprocessing token of the last kind, as when a
  character constant or string literal is not closed on its line. Here: the scanner reads the quote
  with what follows it as a loose literal (`LooseLiteral`), as Clang and GCC read literals: up to
  the same quote, a backslash taking the character after it, or else to the end of the line. This
  keeps the scanner linear on lines of unmatched quotes. -/
  | quoteOther
  /-- **ID 6.4p4, 6.4.7p3** (J.3.11): header names are recognized only within `#include`
  directives and in implementation-defined places within `#pragma` directives. Here: the lexer
  takes the context as its `header` flag; the scanner's examples recognize them in no `#pragma`. -/
  | headerContext
  /-- **DD 6.4p4**: where header names are recognized, a sequence that could be a header name or a
  string literal is the former. The languages here do not tell the two apart; whoever reads the
  kind of such a token takes it as a header name. -/
  | headerOverString
  /-- **DD 6.4p4**: the longest token comes first, even where header names are recognized. Here:
  `#include "a\"b"` gives the string literal `"a\"b"`, not the header name `"a\"` (6.4.7p3 makes
  the `\` undefined anyway). Some compilers read the header name. -/
  | longestOverHeader
  /-- **DD 6.4.9p1–2, 6.4p4**: at the start of a lexeme, `/*` and `//` begin comments, though `/`
  is a punctuator. Longest match agrees, except for a partial comment (`partialComment`). -/
  | commentPrecedence
  /-- **ID 6.4.2.1p1, 6.4.2.1p3** (J.3.3): the other characters allowed in identifiers, and their
  universal character names. Here: none, so `$` and extended characters are tokens of the last
  kind, as in the example of 6.4.7p4. -/
  | identifierCharacters
  /-- **UB 6.4.2.1p3** (J.2): a universal character name in an identifier outside the ranges of
  Annex D.1, or one from D.2 first. Not checked here. -/
  | ucnInIdentifier
  /-- **CV 6.4.3p2**: a universal character name for a character below `00A0` other than `$`, `@`
  and `` ` ``, or from `D800` to `DFFF`. Not checked here. -/
  | ucnShortIdentifier
  /-- **DD 6.4.4.4p7**: the grammar derives an octal or hexadecimal escape sequence followed by
  more digits in several ways (`'\0223'` as `\022` `3` or as `\0` `2` `2` `3`); its value takes the
  longest escape sequence. Here: the lexer reads one digit per escape; the tokens are the same. -/
  | escapeDigits
  /-- **DD 6.4.4.4p8 (footnote 78), 6.4p3**: a backslash followed by any other character is no
  escape sequence. Here: `'\q'` is no character constant, so its `'` is a preprocessing token of
  the last kind (`quoteOther`), which the scanner reads as the loose literal `'\q'`. -/
  | invalidEscape
  /-- **DD 6.4.4.4p1**: C17 has no `u8` character constant. Here: `u8'x'` is the identifier `u8`
  and the character constant `'x'`. -/
  | noU8CharacterConstant
  /-- **UB 6.4.7p3** (J.2): `'`, `\`, `"`, `//` or `/*` between `<` and `>`, or `'`, `\`, `//` or
  `/*` between `"` and `"`, in a header name. -/
  | headerNameCharacters
  /-- **DD 6.4.9p1, 6.4.7p3**: 6.4.9p1 does not except header names, but 6.4.7p3 makes `//` and
  `/*` within them undefined. Here: the header name, by longest match. -/
  | commentInHeaderName
  deriving DecidableEq, Repr

namespace Behavior

public
def kind : Behavior → Kind
  | sourceFileEnd | partialComment | partialToken | nonBasicCharacter | quoteOther | ucnInIdentifier
  | headerNameCharacters => .undefined
  | sourceCharacters | whiteSpaceRetained | headerContext | identifierCharacters =>
    .implementationDefined
  | extendedCharacters => .localeSpecific
  | ucnShortIdentifier => .constraint
  | whiteSpaceRuns | commentNewLines | lineCounter | otherCategory | headerOverString
  | longestOverHeader | commentPrecedence | escapeDigits | invalidEscape | noU8CharacterConstant
  | commentInHeaderName | trigraphOrder => .deduced

/-- Where the standard says so. -/
public
def ref : Behavior → String
  | sourceCharacters => "5.1.1.2p1 (phase 1)"
  | trigraphOrder => "5.1.1.2p1 (phase 1), 5.2.1.1p1"
  | extendedCharacters => "5.2.1p1"
  | sourceFileEnd => "5.1.1.2p1 (phase 2)"
  | partialComment | partialToken | whiteSpaceRetained => "5.1.1.2p1 (phase 3)"
  | whiteSpaceRuns => "5.1.1.2p1 (phase 3), 6.4p3"
  | commentNewLines => "5.1.1.2p1 (phase 3), 6.10p2"
  | lineCounter => "6.10.4p2"
  | nonBasicCharacter => "5.2.1p3"
  | otherCategory => "6.4p1, 6.4p3"
  | quoteOther => "6.4p3"
  | headerContext => "6.4p4, 6.4.7p3"
  | headerOverString | longestOverHeader => "6.4p4"
  | commentPrecedence => "6.4.9p1-2, 6.4p4"
  | identifierCharacters => "6.4.2.1p1, 6.4.2.1p3"
  | ucnInIdentifier => "6.4.2.1p3"
  | ucnShortIdentifier => "6.4.3p2"
  | escapeDigits => "6.4.4.4p7"
  | invalidEscape => "6.4.4.4p8"
  | noU8CharacterConstant => "6.4.4.4p1"
  | headerNameCharacters => "6.4.7p3"
  | commentInHeaderName => "6.4.9p1, 6.4.7p3"

end Behavior
