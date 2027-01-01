import C17.Example.Scanner

/-! # Examples: phases 1 to 3 over bytes, from the standard -/

namespace FiniteStream

-- 5.2.1.1p2, EXAMPLE 1, read to preprocessing tokens
#guard tokens "??=define arraycheck(a, b) a??(b??) ??!??! b??(a??)" ==
  ["#", "define", "arraycheck", "(", "a", ",", "b", ")", "a", "[", "b", "]", "||", "b", "[", "a",
   "]"]
-- 6.4.9p3, EXAMPLE: splices continue line comments, in two ways
#guard (scan
    "//\\\ni(); // part of a two-line comment\n/\\\n/ j(); // part of a two-line comment\nk").map
    (·.kind) == ["line", "space", "line", "space", "pp-token"]
-- the trigraph `??/` splices too
#guard tokens "a??/\nb" == ["ab"]
-- UTF-8: an extended character is a preprocessing token of the last kind (**LS 5.2.1p3**)
#guard tokens "x = \"é\" + é;" == ["x", "=", "\"é\"", "+", "é", ";"]

end FiniteStream
