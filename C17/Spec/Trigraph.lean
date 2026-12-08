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

/-- The character for which the trigraph sequence `??c` stands (5.2.1.1p1). -/
def trigraph? : Char → Option Char
  | '=' => some '#' | '(' => some '[' | '/' => some '\\' | ')' => some ']' | '\'' => some '^'
  | '<' => some '{' | '!' => some '|' | '>' => some '}' | '-' => some '~' | _ => none

/-- **5.2.1.1p1**: every trigraph sequence replaced by its character. No trigraph sequence ends in
`?`, so two never overlap, and replacing them from the left replaces them all. -/
def trigraphs : List Char → List Char
  | '?' :: '?' :: c :: w => match trigraph? c with
    | some d => d :: trigraphs w
    | none => '?' :: trigraphs ('?' :: c :: w)
  | c :: w => c :: trigraphs w
  | [] => []


@[simp] theorem trigraphs_nil : trigraphs [] = [] := by rw [trigraphs]

theorem trigraphs_qq_of_none {c : Char} {w : List Char} (h : trigraph? c = none) :
    trigraphs ('?' :: '?' :: c :: w) = '?' :: trigraphs ('?' :: c :: w) := by
  rw [trigraphs, h]

theorem trigraphs_of_ne {c : Char} {w : List Char} (h : c ≠ '?') :
    trigraphs (c :: w) = c :: trigraphs w := by
  match c, w with
  | '?', _ => exact absurd rfl h
  | c, [] => rw [trigraphs]; simp_all
  | c, [_] => rw [trigraphs]; simp_all
  | c, _ :: _ :: _ => rw [trigraphs]; simp_all

theorem trigraphs_q_of_ne {d : Char} {w : List Char} (h : d ≠ '?') :
    trigraphs ('?' :: d :: w) = '?' :: trigraphs (d :: w) := by
  match d, w with
  | '?', _ => exact absurd rfl h
  | d, w => rw [trigraphs]; simp_all
