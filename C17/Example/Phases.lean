import C17.Proof.Scanner
import C17.Impl.Phase3.Collect
import C17.Theory.Phases

/-! # Examples: translation phases 1 to 3, from the standard -/

/-! ## Phase 1: trigraph sequences -/

-- 5.2.1.1p2, EXAMPLE 1
#guard trigraphs "??=define arraycheck(a, b) a??(b??) ??!??! b??(a??)".toList =
  "#define arraycheck(a, b) a[b] || b[a]".toList
-- 5.2.1.1p3, EXAMPLE 2: `???/` is `?` and then the trigraph sequence `??/`
#guard trigraphs "printf(\"Eh???/n\");".toList = "printf(\"Eh?\\n\");".toList

/-! ## Phase 2: line splicing -/

-- 6.4.9p3, EXAMPLE: `//\` and a new-line continue a line comment
#guard splices "//\\\ni(); // part of a two-line comment".toList =
  "//i(); // part of a two-line comment".toList
-- consecutive splices, and a backslash that ends the input
#guard splices "a\\\n\\\nb\\".toList = "ab\\".toList

/-! ## Phase 3: comments and preprocessing tokens -/

namespace FiniteStream

/-- A piece of phase 3's output, for the examples. -/
structure Piece where
  kind : String
  line : Nat
  offset : Nat
  length : Nat
  text : String
  undefined : List Behavior
  deriving BEq, Repr

/-- Phases 1 to 3 over `src`, by the loop that `c17scan` runs: each run of white space and each
lexeme, with its physical line from 0, its offset and length, and the undefined behavior reported
there.

* **DD 5.1.1.2p1, phase 3; 6.10p2** `Behavior.commentNewLines`: a block comment's own new-lines
  do not start a line.
* **ID 6.4p4** `Behavior.headerContext`: no place within `#pragma` recognizes header names. -/
def scan (src : String) : List Piece :=
  match Utf8.Source.check src.toUTF8 with
  | .error _ => []
  | .ok s =>
    let (st, es) := s.collect false
    es.toList.map fun e =>
      let i := byteOffset e.start
      { kind := e.kind?.elim "space" (·.name)
        line := (LineCounter.advance s.bytes {} i).line
        offset := i.toNat
        length := e.length
        text := e.text
        undefined := st.undefined.toList.filterMap fun (_, j, b) => if j = i.toNat then some b else none }

/-- The undefined behavior that phases 1 to 3 report over `src`: line, offset and which. -/
def undefined (src : String) : List (Nat × Nat × Behavior) :=
  match Utf8.Source.check src.toUTF8 with
  | .error _ => []
  | .ok s => (s.count false).undefined.toList

/-- The preprocessing tokens of `src`. -/
def tokens (src : String) : List String :=
  (scan src).filterMap fun p => if p.kind = "pp-token" then some p.text else none

/-- The pieces of `src`, as kind, line, offset and length. -/
def pieces (src : String) : List (String × Nat × Nat × Nat) :=
  (scan src).map fun p => (p.kind, p.line, p.offset, p.length)

-- 6.4p6, EXAMPLE 2: longest match, even where it makes an invalid expression
#guard tokens "x+++++y" == ["x", "++", "++", "+", "y"]
#guard tokens "1Ex 1E1 .5..e+.1e+5" == ["1Ex", "1E1", ".5..e+.1e+5"]

-- 6.4.4.4p12–15, EXAMPLES 1–4: each a single character constant
#guard tokens "'\\0' '\\xFF' '\\x123' '\\0223' L'\\1234' 'ab'" ==
  ["'\\0'", "'\\xFF'", "'\\x123'", "'\\0223'", "L'\\1234'", "'ab'"]
-- **DD 6.4.4.4p1** `Behavior.noU8CharacterConstant`
#guard tokens "u8'x' u'x' U'x'" == ["u8", "'x'", "u'x'", "U'x'"]

-- 6.4.5p8–9, EXAMPLES 1–2: string literals stay separate tokens until phase 6
#guard tokens "\"\\x12\" \"3\"" == ["\"\\x12\"", "\"3\""]
#guard tokens "\"a\" \"b\" L\"c\"" == ["\"a\"", "\"b\"", "L\"c\""]
#guard tokens "u\"a\" u\"b\" u\"c\" u8\"d\"" == ["u\"a\"", "u\"b\"", "u\"c\"", "u8\"d\""]

-- 6.4.6p3: digraphs
#guard tokens "<: :> <% %> %: %:%:" == ["<:", ":>", "<%", "%>", "%:", "%:%:"]

-- 6.4.7p4, EXAMPLE: header names only within `#include`
#guard tokens "0x3<1/a.h>1e2\n#include <1/a.h>\n#define const.member@$" ==
  ["0x3", "<", "1", "/", "a", ".", "h", ">", "1e2",
   "#", "include", "<1/a.h>",
   "#", "define", "const", ".", "member", "@", "$"]

-- 6.4.9p3, EXAMPLE: comments (the line splices are phase 2's)
#guard tokens "\"a//b\" // four-character string literal" == ["\"a//b\""]
#guard tokens "#include \"//e\" // undefined behavior" == ["#", "include", "\"//e\""]
#guard tokens "// */ // comment, not syntax error" == []
#guard tokens "f = g/**//h; // equivalent to f = g / h;" == ["f", "=", "g", "/", "h", ";"]
#guard tokens "/*//*/ l(); // equivalent to l();" == ["l", "(", ")", ";"]
#guard tokens "m = n//**/o\n+ p; // equivalent to m = n + p;" == ["m", "=", "n", "+", "p", ";"]

-- 6.10.2p7, EXAMPLE 1
#guard tokens "#include <stdio.h>\n%:include \"myprog.h\"" ==
  ["#", "include", "<stdio.h>", "%:", "include", "\"myprog.h\""]
-- **DD** `Behavior.commentNewLines`: the comment is one space, so this `#` starts no line
#guard tokens "x /*\n*/ #include <a.h>" == ["x", "#", "include", "<", "a", ".", "h", ">"]
#guard tokens "x\n/* c */ #include <a.h>" == ["x", "#", "include", "<a.h>"]
#guard tokens "#include\n<a.h>" == ["#", "include", "<", "a", ".", "h", ">"]

-- 6.10.3.3p4, EXAMPLE
#guard tokens "#define hash_hash # ## #\nchar p[] = join(x, y);" ==
  ["#", "define", "hash_hash", "#", "##", "#", "char", "p", "[", "]", "=", "join", "(", "x", ",",
   "y", ")", ";"]

-- 6.10.3.5p5, EXAMPLE 3
#guard tokens "#define h g(~\np() i[q()] = { q(1), r(2,3), r(4,), r(,5), r(,) };" ==
  ["#", "define", "h", "g", "(", "~",
   "p", "(", ")", "i", "[", "q", "(", ")", "]", "=", "{", "q", "(", "1", ")", ",",
   "r", "(", "2", ",", "3", ")", ",", "r", "(", "4", ",", ")", ",", "r", "(", ",", "5", ")", ",",
   "r", "(", ",", ")", "}", ";"]

-- 6.10.3.5p6, EXAMPLE 4: `@` and `\` are tokens of the last kind
#guard tokens
    "fputs(str(strncmp(\"abc\\0d\", \"abc\", '\\4') // this goes away\n== 0) str(: @\\n), s);" ==
  ["fputs", "(", "str", "(", "strncmp", "(", "\"abc\\0d\"", ",", "\"abc\"", ",", "'\\4'", ")",
   "==", "0", ")", "str", "(", ":", "@", "\\", "n", ")", ",", "s", ")", ";"]
#guard tokens "#include xstr(INCFILE(2).h)" ==
  ["#", "include", "xstr", "(", "INCFILE", "(", "2", ")", ".", "h", ")"]

-- 6.10.3.5p9, EXAMPLE 7
#guard tokens "#define showlist(...) puts(#__VA_ARGS__)" ==
  ["#", "define", "showlist", "(", "...", ")", "puts", "(", "#", "__VA_ARGS__", ")"]

-- 6.10.9p2, EXAMPLE: `\l` is no escape sequence, and no `#pragma` place recognizes header names;
-- **UB 6.4p3** `Behavior.quoteOther`: the `"` of the last kind is read loosely, to the next `"`
#guard (scan "#pragma listing on \"..\\listing.dir\"").filterMap
    (fun p => if p.kind = "space" then none else some (p.kind, p.text)) ==
  [("pp-token", "#"), ("pp-token", "pragma"), ("pp-token", "listing"), ("pp-token", "on"),
   ("loose", "\"..\\listing.dir\"")]
#guard tokens "_Pragma (\"listing on \\\"..\\\\listing.dir\\\"\")" ==
  ["_Pragma", "(", "\"listing on \\\"..\\\\listing.dir\\\"\"", ")"]
#guard tokens "LISTING (..\\listing.dir)" ==
  ["LISTING", "(", ".", ".", "\\", "listing", ".", "dir", ")"]

-- 6.4.2.2p3, EXAMPLE, and universal character names in identifiers
#guard tokens "printf(\"%s\\n\", __func__);" ==
  ["printf", "(", "\"%s\\n\"", ",", "__func__", ")", ";"]
#guard tokens "\\u00C0x \\U0001F600 \\u00C" == ["\\u00C0x", "\\U0001F600", "\\", "u00C"]

-- white space and comments, with line, offset and length; lines count from 0
#guard pieces "a /* x\n y */ b\n// c\nd" ==
  [("pp-token", 0, 0, 1), ("space", 0, 1, 1), ("block", 0, 2, 10), ("space", 1, 12, 1),
   ("pp-token", 1, 13, 1), ("space", 1, 14, 1), ("line", 2, 15, 4), ("space", 2, 19, 1),
   ("pp-token", 3, 20, 1)]
#guard pieces "  \t\n\n  x" == [("space", 0, 0, 7), ("pp-token", 2, 7, 1)]

-- undefined behavior that phase 3 sees
#guard (scan "x /* never closed").map (·.undefined) == [[], [], [.partialComment]]
#guard (scan "'abc").map (·.undefined) == [[.quoteOther]]
-- **UB 6.4p3** `Behavior.quoteOther`: an unclosed literal runs to the end of its line; `'\q'`
-- (`Behavior.invalidEscape`) and `''` are read whole; a backslash takes the quote after it
#guard (scan "c = 'x; d\ne").map (fun p => (p.kind, p.text)) ==
  [("pp-token", "c"), ("space", " "), ("pp-token", "="), ("space", " "), ("loose", "'x; d"),
   ("space", "\n"), ("pp-token", "e")]
#guard (scan "'\\q'+''+\"\\\"").map (fun p => (p.kind, p.text)) ==
  [("loose", "'\\q'"), ("pp-token", "+"), ("loose", "''"), ("pp-token", "+"), ("loose", "\"\\\"")]
#guard (scan "#include <a\\b.h>").map (·.undefined) == [[], [], [], [.headerNameCharacters]]
#guard (scan "#include \"a//b.h\"").map (·.undefined) == [[], [], [], [.headerNameCharacters]]
#guard (scan "#include \"a.h\"").map (·.undefined) == [[], [], [], []]
-- **UB 5.1.1.2p1, phase 2** `Behavior.sourceFileEnd`: no new-line at the end, or a spliced one
#guard undefined "a;\nb;" == [(1, 5, .sourceFileEnd)]
#guard undefined "a;\\\n" == [(1, 4, .sourceFileEnd)]
#guard undefined "a;??/\n" == [(1, 6, .sourceFileEnd)]
#guard undefined "a;\n" == []
#guard undefined "" == []

/-! ## The phases together -/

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
