module

public import C17.Spec.Characters
public import C17.Spec.List

@[expose] public section

/-! # Comments (6.4.9) and white space (5.1.1.2)

Translation phase 3 decomposes the source into preprocessing tokens and sequences of white-space
characters, including comments; it replaces each comment by one space and keeps new-lines
(5.1.1.2p1, phase 3). These are the languages of the white space and the comments; the scanner
reads them, with the tokens, from logical source lines.

* **ID 5.1.1.2p1, phase 3** `Behavior.whiteSpaceRetained`: white space is kept, as `WhiteSpaces`.
* **DD 5.1.1.2p1, phase 3; 6.4p3** `Behavior.whiteSpaceRuns`: the white space between two lexemes
  is one run of white-space characters, new-lines included; comments are lexemes of their own. -/

/-- A sequence of white-space characters (6.4p3), maybe empty. -/
def WhiteSpaces (w : List Char) : Prop := w.All WhiteSpace

/-- `/*`, then everything up to the first `*/` after it, which ends the comment (6.4.9p1). -/
def BlockComment (w : List Char) : Prop :=
  ∃ s, w = '/' :: '*' :: s ++ ['*', '/'] ∧ ¬['*', '/'] <:+: s

/-- `//`, then characters up to, but not including, a new-line (6.4.9p2).

**UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: a source file ends in a new-line, so a line
comment always has one after it; here it may also end at the end of the input. -/
def LineComment (w : List Char) : Prop := ∃ s, w = '/' :: '/' :: s ∧ ∀ c ∈ s, c ≠ '\n'

/-- `/*` with no `*/` after it: what a source file that ends in a partial comment ends in.

**UB 5.1.1.2p1, phase 3; 4p2** `Behavior.partialComment`. -/
def PartialComment (w : List Char) : Prop := ∃ s, w = '/' :: '*' :: s ∧ ¬['*', '/'] <:+: s
