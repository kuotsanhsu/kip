module

@[expose] public section

/-! # Line splicing (translation phase 2)

**5.1.1.2p1, phase 2**: each instance of a backslash immediately followed by a new-line is
deleted, splicing physical source lines into logical source lines.

The specification, `splices`, works on lists of characters. The implementation, `Splices ρ`,
reads any stream of characters with its splices deleted; at runtime it is the inner stream itself,
and an ordinary character costs one comparison with `\`. Its positions are the inner stream's, so a
position after splicing still says where it is in the file, physical line included.

* **UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: a nonempty source file ends in a new-line
  not preceded by a backslash; here a splice at the very end simply deletes the last new-line. -/

/-- §5.1.1.2p1, phase 2  *line splicing*:
each instance of a backslash character (`\`) immediately followed by a new-line character is
deleted, splicing physical source lines to form logical source lines.
-/
def splices : List Char → List Char
  | '\\' :: '\n' :: w => splices w
  | c :: w => c :: splices w
  | [] => []
