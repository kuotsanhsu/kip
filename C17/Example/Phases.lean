import C17.Impl.FastPath
import C17.Example.Scanner

/-! # Examples: phases 1 to 3 over bytes, from the standard -/

open FiniteStream

section Examples

/-- Phases 1 to 3 over `src`, as the scanner's example pieces. -/
def scanPhases (src : String) : List Piece :=
  match Utf8.Source.check src.toUTF8 with
  | .ok s => scan.go (Phase2.start s) (src.length + 1) [] (.startLoc _)
  | .error _ => []

def tokensPhases (src : String) : List String :=
  (scanPhases src).filterMap fun p => if p.kind = "pp-token" then some p.text else none

-- 5.2.1.1p2, EXAMPLE 1, read to preprocessing tokens
#guard tokensPhases "??=define arraycheck(a, b) a??(b??) ??!??! b??(a??)" ==
  ["#", "define", "arraycheck", "(", "a", ",", "b", ")", "a", "[", "b", "]", "||", "b", "[", "a",
   "]"]
-- 6.4.9p3, EXAMPLE: splices continue line comments, in two ways
#guard (scanPhases
    "//\\\ni(); // part of a two-line comment\n/\\\n/ j(); // part of a two-line comment\nk").map
    (·.kind) == ["line", "space", "line", "space", "pp-token"]
-- the trigraph `??/` splices too
#guard tokensPhases "a??/\nb" == ["ab"]
-- UTF-8: an extended character is a preprocessing token of the last kind (**LS 5.2.1p3**)
#guard tokensPhases "x = \"é\" + é;" == ["x", "=", "\"é\"", "+", "é", ";"]

end Examples
