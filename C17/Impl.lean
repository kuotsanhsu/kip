module

public import C17.Impl.ByteArray
public import C17.Impl.Small
public import C17.Impl.CharSet
public import C17.Impl.CharactersLexer
public import C17.Impl.CommentLexer
public import C17.Impl.FastPath
public import C17.Impl.FastPath.Munch
public import C17.Impl.FastPath.Span
public import C17.Impl.FiniteStream
public import C17.Impl.IntegerConstantLexer
public import C17.Impl.Iter
public import C17.Impl.Lexeme
public import C17.Impl.Lexer
public import C17.Impl.Loc
public import C17.Impl.Model
public import C17.Impl.Blocks
public import C17.Impl.NewLines
public import C17.Impl.Phases
public import C17.Impl.Plain
public import C17.Impl.PPTokenBase
public import C17.Impl.Automaton
public import C17.Impl.Automaton.Run
public import C17.Impl.Automaton.Words
public import C17.Impl.TokenAutomaton
public import C17.Impl.TokenAutomaton.Complete
public import C17.Impl.TokenAutomaton.Lang
public import C17.Impl.TokenAutomaton.Sound
public import C17.Impl.PreprocessingTokenLexer
public import C17.Impl.Scan
public import C17.Impl.Scan.Phase2
public import C17.Impl.Scanner
public import C17.Impl.Scanner.Cases
public import C17.Impl.Splice
public import C17.Impl.Trigraph
public import C17.Impl.Utf8

/-! # The implementation

The code that runs, with the proofs it carries: lexers built from combinators that return their
longest-match proof (`Lexer`), the stream layers of phases 1 and 2 whose characters are the
specification's list functions by construction, the scanner of phase 3, and the fast path proved
equal to it. Importing this and `C17.Spec` is enough to use it; the separate proofs
in `C17.Proof` need not be checked again to run it. -/
