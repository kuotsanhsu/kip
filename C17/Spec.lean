module

public import C17.Spec.Behavior
public import C17.Spec.Characters
public import C17.Spec.Comment
public import C17.Spec.Grammar
public import C17.Spec.IntegerConstant
public import C17.Spec.MaxMunch
public import C17.Spec.Identifier
public import C17.Spec.Literal
public import C17.Spec.PreprocessingToken
public import C17.Spec.Splice
public import C17.Spec.Trigraph

@[expose] public section

/-! # The specification

What C17 says, transcribed: the lexical grammar of 6.4 and A.1 as predicates on words
(`PreprocessingToken`, `Identifier`, `CharacterConstant`, `StringLiteral`, `IntegerConstant`,
comments), translation phases 1 and 2 as list functions (`trigraphs`, `splices`), longest match
(`MaxMunch`), and the catalogue of undefined, implementation-defined and deduced behaviour
(`Behavior`), each tagged with its paragraph. Each definition opens with the paragraph it
transcribes (§) and the standard's own syntax. Nothing here is code that runs; nothing here
imports the implementation. Nothing here is a proof either: facts about these definitions are in
`C17.Theory`, and their decidability in `C17.Decidable`. -/
