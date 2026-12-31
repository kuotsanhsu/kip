module

public import C17.Proof.Lines
public import C17.Proof.PreprocessingToken
public import C17.Proof.Scan
public import C17.Proof.Scanner
public import C17.Proof.Utf8

/-! # Correctness proofs

Theorems about the implementation that the code itself does not need: that the UTF-8 cursor reads
the file's characters, what phase 3 returns at the end, at white space and at comments, that its
pieces concatenate back to the input, how lines are counted, when a header name is undefined, and
that the fast path changes nothing that `c17scan` prints. -/
