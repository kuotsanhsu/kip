module

public import C17.Spec.Characters

/-! # Comments (6.4.9) and white space (5.1.1.2)

Translation phase 3 decomposes the source into preprocessing tokens and sequences of white-space
characters, including comments; it replaces each comment by one space and keeps new-lines
(5.1.1.2p1, phase 3). These are the languages of the white space and the comments; the scanner
reads them, with the tokens, from logical source lines.

* **ID 5.1.1.2p1, phase 3** `Behavior.whiteSpaceRetained`: white space is kept, as `WhiteSpaces`.
* **DD 5.1.1.2p1, phase 3; 6.4p3** `Behavior.whiteSpaceRuns`: the white space between two lexemes
  is one run of white-space characters, new-lines included; comments are lexemes of their own. -/

/-- §6.4p3  *white space*:
comments, or white-space characters, or both.

Here only the white-space characters, as many as follow one another, possibly none: comments are
lexemes of their own (**DD 5.1.1.2p1, phase 3; 6.4p3** `Behavior.whiteSpaceRuns`).
-/
@[expose]
public
def WhiteSpaces (w : List Char) : Prop := ∀ c ∈ w, WhiteSpace c

/-- §6.4.9p1  *comment*:
the characters `/*` introduce a comment, and the characters `*/` terminate it.

So `/*`, then everything up to the first `*/` after it; comments do not nest (footnote 84).
-/
@[expose]
public
def BlockComment (w : List Char) : Prop :=
  ∃ s, w = '/' :: '*' :: s ++ ['*', '/'] ∧ ¬['*', '/'] <:+: s

/-- §6.4.9p2  *comment*:
the characters `//` introduce a comment that includes all multibyte characters up to, but not
including, the next new-line character.

**UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: a source file ends in a new-line, so a line
comment always has one after it; here it may also end at the end of the input.
-/
@[expose]
public
def LineComment (w : List Char) : Prop := ∃ s, w = '/' :: '/' :: s ∧ ∀ c ∈ s, c ≠ '\n'

/-- §5.1.1.2p1, phase 3  *partial comment*:
a source file shall not end in a partial comment.

So `/*` with no `*/` after it: what a source file that ends in a partial comment ends in
(**UB 5.1.1.2p1, phase 3; 4p2** `Behavior.partialComment`).
-/
@[expose]
public
def PartialComment (w : List Char) : Prop := ∃ s, w = '/' :: '*' :: s ∧ ¬['*', '/'] <:+: s
