import C17.Impl.ByteArray
import C17.Impl.Small
import C17.Impl.CharSet
import C17.Impl.CharactersLexer
import C17.Impl.CommentLexer
import C17.Impl.FastPath
import C17.Impl.FiniteStream
import C17.Impl.IntegerConstantLexer
import C17.Impl.Iter
import C17.Impl.Lexeme
import C17.Impl.Lexer
import C17.Impl.Loc
import C17.Impl.Model
import C17.Impl.Phases
import C17.Impl.Plain
import C17.Impl.PPTokenBase
import C17.Impl.Automaton
import C17.Impl.Automaton.Run
import C17.Impl.TokenAutomaton
import C17.Impl.TokenAutomaton.Complete
import C17.Impl.TokenAutomaton.Lang
import C17.Impl.TokenAutomaton.Sound
import C17.Impl.PreprocessingTokenLexer
import C17.Impl.Scan
import C17.Impl.Scanner
import C17.Impl.Splice
import C17.Impl.Trigraph
import C17.Impl.Utf8

/-! # The implementation

The code that runs, with the proofs it carries: lexers built from combinators that return their
longest-match proof (`Lexer`), the stream layers of phases 1 and 2 whose characters are the
specification's list functions by construction, the scanner of phase 3, and the fast path proved
equal to it by `@[csimp]`. Importing this and `C17.Spec` is enough to use it; the separate proofs
in `C17.Proof` need not be checked again to run it. -/
