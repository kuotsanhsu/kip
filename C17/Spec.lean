import C17.Spec.Behavior
import C17.Spec.Characters
import C17.Spec.Comment
import C17.Spec.Grammar
import C17.Spec.IntegerConstant
import C17.Spec.List
import C17.Spec.MaxMunch
import C17.Spec.PreprocessingToken
import C17.Spec.Splice
import C17.Spec.Trigraph

/-! # The specification

What C17 says, transcribed: the lexical grammar of 6.4 and A.1 as predicates on words
(`PreprocessingToken`, `IntegerConstant`, comments), translation phases 1 and 2 as list functions
(`trigraphs`, `splices`), longest match (`MaxMunch`), and the catalogue of undefined,
implementation-defined and deduced behaviour (`Behavior`), each tagged with its paragraph. Nothing
here is code that runs; nothing here imports the implementation. -/
