/-! # Line splicing (translation phase 2)

**5.1.1.2p1, phase 2**: each instance of a backslash immediately followed by a new-line is
deleted, splicing physical source lines into logical source lines.

The specification, `splices`, works on lists of characters. The implementation, `Splices ρ`,
reads any stream of characters with its splices deleted; at runtime it is the inner stream itself,
and an ordinary character costs one comparison with `\`. Its positions are the inner stream's, so a
position after splicing still says where it is in the file, physical line included.

* **UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: a nonempty source file ends in a new-line
  not preceded by a backslash; here a splice at the very end simply deletes the last new-line. -/

/-- **5.1.1.2p1, phase 2**: every backslash immediately followed by a new-line deleted, with the
new-line. -/
def splices : List Char → List Char
  | '\\' :: '\n' :: w => splices w
  | c :: w => c :: splices w
  | [] => []

@[simp] theorem splices_nil : splices [] = [] := by rw [splices]

theorem splices_of_ne {c : Char} {w : List Char} (h : c ≠ '\\') : splices (c :: w) = c :: splices w := by
  match c, w with
  | '\\', _ => exact absurd rfl h
  | c, [] => rw [splices]; simp_all
  | c, _ :: _ => rw [splices]; simp_all

theorem splices_bs_of_ne {d : Char} {w : List Char} (h : d ≠ '\n') :
    splices ('\\' :: d :: w) = '\\' :: splices (d :: w) := by
  rw [splices]; simp_all

theorem splices_bs_nil : splices ['\\'] = ['\\'] := by simp [splices]
