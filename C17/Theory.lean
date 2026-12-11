module

public import C17.Theory.Comment
public import C17.Theory.Grammar
public import C17.Theory.IntegerConstant
public import C17.Theory.MaxMunch
public import C17.Theory.PreprocessingToken
public import C17.Theory.Splice
public import C17.Theory.Trigraph

@[expose] public section

/-! # Facts about the specification

Lemmas about the definitions of `C17.Spec` that the implementation's proofs use: how `Star` and
`Plus` words split, how longest matches compose, the equations of `splices`, and which characters
each kind of preprocessing token starts with, holds and ends before. -/
