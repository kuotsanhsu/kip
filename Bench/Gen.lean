import C17.Spec.PreprocessingToken

/-! # Test cases for the benchmarks

The cases are built the way the generators of a competitive-programming problem are (Library
Checker's `gen/`, AtCoder's and Codeforces' test families): each *family* isolates one performance
characteristic of `c17scan`, so that a regression shows up in the case that exercises it instead of
being averaged away in a realistic file. The families come from what the code does, not from
guessing:

* `mix_*`: realistic mixes, one per kind of C source (the "random" cases).
* `fast_*`: every lexeme read by one branch of `Phase2.elementSub`, the fast path (the "max" cases
  for throughput of each branch). `fast_solo` has the most lexemes per byte there can be.
* `bail_*`: every lexeme read first by a fast-path branch that then gives up at its last byte, so
  that the verified lexers read it again (the worst case of the fast path, about twice the work).
* `model_*`: what only the verified lexers read: trigraph sequences, splices, universal character
  names, escape sequences, header names, digraphs, and the `u`/`U`/`L` prefixes, which start tokens
  of three kinds.
* `edge_*`: one lexeme as long as the file, a partial comment to the end, a line of unmatched
  quotes (once quadratic), a flood of undefined behavior, control characters, and ill-formed UTF-8
  at the very end. Those whose description says *unlikely* are like no C source: a loss there is
  accepted for a gain in the rest.
* `utf8_*`: characters of one, two, three or four bytes, for the cost of decoding.

Like a coverage-guided fuzzer, the generators use a dictionary taken from the specification (the
`punctuators`, the trigraph sequences, the prefixes) and mutate token boundaries (a splice, a `?`, a
non-ASCII character right after a token), but they aim at each branch directly, since the branches
are known. `c17bench profile` checks that each case does hit the branch it is for, as a validator
checks a test's constraints. -/

namespace Bench

/-- SplitMix64: small, fast, and the same on every platform. -/
structure Rng where
  state : UInt64

@[inline]
def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

structure GenState where
  rng : Rng
  out : String

/-- A generator: a random source and the text written so far. -/
abbrev Gen := StateM GenState

/-- A number below `n` (which must be positive). -/
@[inline]
def below (n : Nat) : Gen Nat :=
  modifyGet fun st => let (x, r) := st.rng.next; (x.toNat % n, { st with rng := r })

/-- A number from `lo` to `hi`, both included. -/
@[inline]
def between (lo hi : Nat) : Gen Nat := return lo + (← below (hi - lo + 1))

/-- True `percent` times out of 100. -/
@[inline]
def chance (percent : Nat) : Gen Bool := return (← below 100) < percent

@[inline]
def emit (s : String) : Gen Unit := modify fun st => { st with out := st.out ++ s }

@[inline]
def emitChar (c : Char) : Gen Unit := modify fun st => { st with out := st.out.push c }

@[inline]
def pick {α} [Inhabited α] (xs : Array α) : Gen α := return xs[← below xs.size]?.getD default

/-- `piece`, `n` times. -/
@[inline]
def rep (n : Nat) (piece : Gen Unit) : Gen Unit := do
  for _ in [0:n] do piece

/-- `piece` until the text has `size` bytes. A piece that writes nothing ends it after `size`
tries. -/
def fill (size : Nat) (piece : Gen Unit) : Gen Unit := do
  for _ in [0:size] do
    if (← get).out.utf8ByteSize ≥ size then break
    piece

/-! ## Dictionaries -/

def letters : Array Char := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_".toList.toArray
def digits : Array Char := "0123456789".toList.toArray
def identChars : Array Char := letters ++ digits
def lowerIds : Array String :=
  #["x", "y", "count", "buffer_len", "_tmp", "node", "next", "i", "j", "kMax", "ptr", "size",
    "value", "result", "flags", "mask", "uint32_t", "L", "u", "U"]
def assignOps : Array String := #["=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^="]
def binOps : Array String :=
  #["==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+", "-", "*", "/", "%", "<", ">", "&", "|",
    "^"]
/-- The punctuators of the specification, the fuzzer's dictionary. -/
def puncts : Array String := punctuators.toArray
/-- One-byte punctuators that no punctuator continues: `Plain.isSolo`. -/
def solos : Array String := #["[", "]", "(", ")", "{", "}", "~", ",", ";"]
/-- Punctuators that the fast path reads in one or two bytes (`isPunct`, `isPunct2Max`). -/
def shortPuncts : Array String :=
  #["+", "-", "*", "&", "!", "=", "^", "|", ":", "#", "%", ">", "->", "++", "--", "&&", "||", "##",
    "+=", "-=", "*=", "%=", "&=", "^=", "|=", "==", "!=", ">=", ":>", "%>"]
/-- Punctuators that the fast path leaves to the verified lexers: their second character could go on
(`Plain.isPunctCont`), and they are no `isPunct2Max`. -/
def longPuncts : Array String := #[">>=", ">>", "%:", "%:%:"]
def trigraphs : Array String := #["??=", "??(", "??)", "??<", "??>", "??!", "??'", "??-", "??/"]

def randWord (chars : Array Char) (lo hi : Nat) : Gen String := do
  let n ← between lo hi
  let mut s := ""
  for _ in [0:n] do
    s := s.push (← pick chars)
  return s

/-- `randWord` over the characters of a string literal. -/
@[inline]
def randOf (chars : String) (lo hi : Nat) : Gen String :=
  randWord chars.toList.toArray lo hi

def ident : Gen String := do
  return (← randWord letters 1 1) ++ (← randWord identChars 0 11)

def mixIdent : Gen String := do
  let w ← pick lowerIds
  if ← chance 30 then return w ++ toString (← below 100) else return w

def mixNumber : Gen String := do
  match ← below 7 with
  | 0 => return "0"
  | 1 => return toString (← below 1000000)
  | 2 => return s!"0x{String.ofList (Nat.toDigits 16 (← below (1 <<< 30)))}u"
  | 3 => return "1.5e-3"
  | 4 => return "0x1.8p+4f"
  | 5 => return "07"
  | _ => return ".25L"

def cjkChar : Gen Char := return Char.ofNat (0x4E00 + (← below (0x9FA5 - 0x4E00)))

def plainChars : Array Char := "abcdefghij klmnopqrst uvwxyz0123456789,.;:()[]+-=".toList.toArray

def plainText (lo hi : Nat) : Gen String :=
  randWord plainChars lo hi

/-! ## Families -/

/-- A family of cases: the generator, given the size in bytes, and what it is for. -/
structure Family where
  name : String
  doc : String
  gen : Nat → Gen Unit

def families : Array Family := #[
  -- Realistic mixes.
  ⟨"mix_code", "assignments with compound operators, subscripts and numbers", fun n => fill n do
    emit s!"  {← mixIdent}[{← mixNumber}] {← pick assignOps} {← mixIdent} {← pick binOps} \
      {← mixNumber};\n"⟩,
  ⟨"mix_comments", "line and block comments around declarations", fun n => fill n do
    if ← chance 50 then emit s!"// {← mixIdent} {← mixIdent} is {← mixNumber} — note\n \
      int {← mixIdent};\n"
    else emit s!"/* {← mixIdent}\n * {← mixIdent} {← mixIdent} ** / {← mixNumber}\n */\n\
      static int {← mixIdent} = {← mixNumber};\n"⟩,
  ⟨"mix_directives", "#define lines with expressions", fun n => fill n do
    emit s!"#define {(← mixIdent).toUpper}({← mixIdent}) (({← mixIdent}) {← pick binOps} \
      {← mixNumber})\n"⟩,
  ⟨"mix_numbers", "floating, hexadecimal and suffixed constants", fun n => fill n do
    emit s!"{← mixIdent} = {← mixNumber} {← pick #["+", "-", "*", "/"]} {← mixNumber}e+\
      {← below 9} - 0x{← below 99}p-2;\n"⟩,
  ⟨"mix_splices", "splices in identifiers, line comments and string literals", fun n => fill n do
    match ← below 3 with
    | 0 => emit s!"int {← mixIdent}\\\n{← mixIdent} = 1;\n"
    | 1 => emit s!"// comment \\\ncontinued {← mixIdent}\n"
    | _ => emit s!"const char *s = \"ab\\\ncd{← mixIdent}\";\n"⟩,
  ⟨"mix_strings", "literals with escapes, universal character names and prefixes", fun n =>
    fill n do
      match ← below 5 with
      | 0 => emit s!"p = \"hello \\\"{← mixIdent}\\\" \\n\\t\";\n"
      | 1 => emit s!"c = '\\x{String.ofList (Nat.toDigits 16 (← below 256))}';\n"
      | 2 => emit s!"w = L\"wide \\u00e9 {← mixIdent}\";\n"
      | 3 => emit "u = u8\"utf-8 \\U0001F600\";\n"
      | _ => emit "q = '\\'' + '\\\\' + 'a';\n"⟩,
  ⟨"mix_trigraphs", "trigraph sequences and lone question marks", fun n => fill n do
    emit s!"??=define {← mixIdent} ??( {← mixIdent} ??) ??< ??> ??! ??' ??- ??/\n?? ? \
      {← mixIdent} = 1;\n"⟩,
  ⟨"mix_utf8", "C with CJK in comments and strings", fun n => fill n do
    let mut s := ""
    for _ in [0:← between 3 11] do s := s.push (← cjkChar)
    emit s!"// {s}\nconst char *{← mixIdent} = \"{s} é ü\";\nint {← mixIdent} = {← mixNumber}; \
      /* ∀ε>0 */\n"⟩,
  ⟨"mix_cjk", "CJK text and emoji, no ASCII but new-lines", fun n => fill n do
    for _ in [0:← between 10 59] do
      if ← chance 90 then emitChar (← cjkChar)
      else emitChar (Char.ofNat (0x1F600 + (← below 0x4F)))
    emitChar '\n'⟩,
  -- One fast-path branch each.
  ⟨"fast_ident", "identifiers of plain bytes", fun n => fill n do
    emit (← ident); emitChar (if ← chance 10 then '\n' else ' ')⟩,
  ⟨"fast_number", "pp-numbers of plain bytes, no signs", fun n => fill n do
    emit (← randWord digits 1 1); emit (← randOf "0123456789abcdfABCDF._xu" 0 11); emitChar ' '⟩,
  ⟨"fast_string", "string literals of plain bytes", fun n => fill n do
    emit s!"\"{← plainText 0 30}\" "⟩,
  ⟨"fast_char", "character constants of plain bytes", fun n => fill n do
    emit s!"'{← randWord identChars 1 2}' "⟩,
  ⟨"fast_solo", "one-byte punctuators and no white space: the most lexemes per byte", fun n =>
    fill n do emit (← pick solos)⟩,
  ⟨"fast_punct", "punctuators of one or two bytes", fun n => fill n do
    emit (← pick shortPuncts); emitChar ' '⟩,
  ⟨"fast_line_comment", "line comments of plain bytes", fun n => fill n do
    emit s!"// {← plainText 0 80}\n"⟩,
  ⟨"fast_block_comment", "block comments of plain bytes, with stars", fun n => fill n do
    emit s!"/* {← plainText 0 60} ** {← plainText 0 60}\n */ "⟩,
  ⟨"fast_space", "white space runs with new-lines, between one-letter identifiers", fun n =>
    fill n do
      emit (← randOf " \t\n\x0B\x0C" 1 40); emitChar 'x'⟩,
  -- Fast path, then the verified lexers again.
  ⟨"bail_punct", "punctuators that go on past what the fast path reads: `>>`, `>>=`, `%:`, `%:%:`", fun n =>
    fill n do emit (← pick longPuncts); emitChar ' '⟩,
  ⟨"bail_ident_q", "identifiers right before `?` (not a trigraph)", fun n => fill n do
    emit s!"{← ident}? "⟩,
  ⟨"bail_ident_utf8", "identifiers right before a non-ASCII character", fun n => fill n do
    emit s!"{← ident}é "⟩,
  ⟨"bail_number_sign", "pp-numbers with an exponent sign", fun n => fill n do
    emit s!"{← randWord digits 1 6}e{← pick #["+", "-"]}{← randWord digits 1 3} "⟩,
  ⟨"bail_string_escape", "string literals with an escape at the end", fun n => fill n do
    emit s!"\"{← plainText 10 60}\\n\" "⟩,
  ⟨"bail_comment_utf8", "block comments with one non-ASCII character before the end", fun n =>
    fill n do emit s!"/* {← plainText 20 200} é */\n"⟩,
  ⟨"bail_dot", "`.` before a digit or `.`", fun n => fill n do
    emit (← pick #[".5 ", "..", "...", ".x ", "1..2 "])⟩,
  -- The verified lexers.
  ⟨"model_trigraph", "trigraph sequences and `??` before other characters", fun n => fill n do
    emit (← pick trigraphs); if ← chance 30 then emit s!"??{← randOf "abc?" 1 1}"⟩,
  ⟨"model_question", "runs of `?`, each a lookahead of two", fun n => fill n do
    emit (← randOf "?" 1 30); emitChar (← pick #[' ', '=', '\n', 'x'])⟩,
  ⟨"model_splice", "a splice between characters of identifiers", fun n => fill n do
    let w ← ident
    for c in w.toList do emitChar c; emit "\\\n"
    emitChar ' '⟩,
  ⟨"model_splice_chain", "long chains of splices", fun n => fill n do
    rep (← between 1 40) (emit "\\\n"); emitChar 'y'⟩,
  ⟨"model_ucn", "identifiers with universal character names", fun n => fill n do
    emit s!"{← ident}\\u00E9{← randWord identChars 0 5}\\U0001F600 "⟩,
  ⟨"model_escape", "string literals full of escape sequences", fun n => fill n do
    emitChar '"'
    rep (← between 1 12) do
      emit (← pick #["\\n", "\\t", "\\x41", "\\101", "\\u00e9", "\\\"", "\\\\", "\\?", "a"])
    emit "\" "⟩,
  ⟨"model_header", "`#include <…>`: header names against the other tokens, by longest match",
    fun n => fill n do emit s!"#{← pick #["", " "]}include <{← ident}/{← ident}.h>\n"⟩,
  ⟨"model_prefix", "`u`, `U`, `L`, `u8`, which start identifiers, strings and character constants", fun n => fill n do
    emit (← pick #["u8\"a\" ", "L'x' ", "U\"z\" ", "u'q' ", "Lx? ", "uu? ", "U8 "])⟩,
  ⟨"model_digraph", "digraphs and punctuators of three characters", fun n => fill n do
    emit (← pick #["<:", ":>", "<%", "%>", "%:", "%:%:", "<<=", "<=", "<<", "<"]); emitChar ' '⟩,
  -- Edge cases.
  ⟨"edge_long_ident", "unlikely: one identifier as long as the file", fun n => do
    emitChar 'a'; fill (n - 1) (emit "abcdefghij0123456789"); emitChar '\n'⟩,
  ⟨"edge_partial_comment", "`/*` with no `*/`, a non-ASCII character at the end", fun n => do
    emit "/* "; fill (n - 4) (emit (← plainText 10 70)); emit "é\n"⟩,
  ⟨"edge_quotes", "lines of unmatched quotes and backslashes, once quadratic", fun n => fill n do
    rep (← between 10 200) (emit (← pick #["'\\", "'", "\"\\", "\\'"])); emitChar '\n'⟩,
  ⟨"edge_undefined", "one quote of the last kind per line: one undefined behavior each", fun n =>
    fill n do emit (← pick #["'\n", "\"\n"])⟩,
  ⟨"edge_control", "control characters and other non-token ASCII", fun n => fill n do
    emitChar (Char.ofNat (← pick #[0, 1, 2, 7, 8, 14, 27, 31, 127, 36, 64, 96])); emitChar ' '⟩,
  ⟨"edge_bad_utf8", "valid text, then one byte that starts no character", fun n => do
    fill (n - 2) (emit s!"{← ident} = {← mixNumber};\n")⟩,
  -- Decoding.
  ⟨"utf8_1", "one-byte characters: ASCII words", fun n => fill n do
    emit (← randWord letters 1 8); emitChar ' '⟩,
  ⟨"utf8_2", "two-byte characters", fun n => fill n do
    rep (← between 1 8) (emitChar (Char.ofNat (0x80 + (← below 0x780)))); emitChar ' '⟩,
  ⟨"utf8_3", "three-byte characters", fun n => fill n do
    rep (← between 1 8) (emitChar (← cjkChar)); emitChar ' '⟩,
  ⟨"utf8_4", "four-byte characters", fun n => fill n do
    rep (← between 1 8) (emitChar (Char.ofNat (0x10000 + (← below 0xF0000)))); emitChar ' '⟩,
  -- Missing fast-path & bailout route isolations.
  ⟨"fast_slash", "`/` and `/=` outside comments", fun n => fill n do
    emit (← pick #["/ ", "/= "])⟩,
  ⟨"fast_dot", "`.` not followed by a digit or `.`", fun n => fill n do
    emit ". "⟩,
  ⟨"fast_lt", "`<`, `<=` and `<<` outside `#include`", fun n => fill n do
    emit (← pick #["< ", "<= ", "<< "])⟩,
  ⟨"bail_space", "white-space runs stopped by `?`, `\\` or non-ASCII", fun n => fill n do
    emit (← randOf " \t\n\x0B\x0C" 1 20)
    emit (← pick #["é", "?", "\\\n"])⟩,
  ⟨"bail_char_escape", "character constants with escapes", fun n => fill n do
    emit (← pick #["'\\n' ", "'\\t' ", "'\\x41' ", "'\\'' ", "'\\\\' ", "'a\\n' "])⟩,
  ⟨"bail_line_comment", "line comments with a non-plain byte before new-line", fun n => fill n do
    emit s!"// {← plainText 10 60} {← pick #["é", "?", "\\\ncont"]}\n"⟩,
  -- Adversarial phase-coupling, longest-match near-misses, directive edges, and long lexemes.
  ⟨"model_trigraph_splice", "trigraph-formed line splices and `??/` chains", fun n => do
    fill (n - 4) do
      match ← below 4 with
      | 0 => rep (← between 1 8) (emit "??/\n"); emitChar 'y'
      | 1 => emit "??/??/\n"
      | 2 => emit s!"{← ident}??/\n{← ident} "
      | _ => emit "??/x "
    emit "??/"⟩,
  ⟨"model_near_miss", "longest-match near-misses: `%:%`, `..`, `u8x`, `e+`/`p-` pp-numbers",
    fun n => fill n do
      match ← below 5 with
      | 0 => emit "%:% "
      | 1 => emit ".. "
      | 2 => emit (← pick #["u8x ", "u8'a' ", "Lx ", "u8\"b\" "])
      | 3 =>
        emitChar '1'
        for k in [0:← between 2 8] do emit (if k % 2 == 0 then "e+" else "p-")
        emit "0 "
      | _ => emit "1e+p-e-p+2 "⟩,
  ⟨"model_directive_edge", "directive state-machine edges for `#include`", fun n => fill n do
    match ← below 5 with
    | 0 => emit s!"#include \"{← ident}/{← ident}.h\"\n"
    | 1 => emit s!"??=include <{← ident}/{← ident}.h>\n"
    | 2 => emit s!"#include /* c */ <{← ident}/{← ident}.h>\n"
    | 3 => emit s!"#include \\\n <{← ident}/{← ident}.h>\n"
    | _ => emit s!"x include <{← ident}>\n"⟩,
  ⟨"edge_long_string", "one string literal as long as the file", fun n => do
    emitChar '"'; fill (n - 3) (emit (← plainText 20 80)); emit "\"\n"⟩,
  ⟨"edge_long_number", "one pp-number as long as the file", fun n => do
    emitChar '1'; fill (n - 2) (emit "0123456789abcdef.e+p-"); emitChar '\n'⟩,
  ⟨"edge_long_splice_line", "unlikely: one identifier as long as the file, spliced every few characters", fun n => do
    fill (n - 2) (emit s!"{← ident}\\\n"); emitChar 'x'; emitChar '\n'⟩,
  ⟨"edge_bad_utf8_overlong", "valid text, then overlong 2-byte sequence (C0 AF)", fun n => do
    fill (n - 3) (emit s!"{← ident} = {← mixNumber};\n")⟩,
  ⟨"edge_bad_utf8_surrogate", "valid text, then UTF-16 surrogate (ED A0 80)", fun n => do
    fill (n - 4) (emit s!"{← ident} = {← mixNumber};\n")⟩,
  ⟨"edge_bad_utf8_truncated", "valid text, then truncated 3-byte sequence at EOF (E4 B8)",
    fun n => do fill (n - 2) (emit s!"{← ident} = {← mixNumber};\n")⟩,
  ⟨"edge_bad_utf8_early", "short valid prefix, invalid byte (80), then valid text", fun n => do
    fill (n - 12) (emit s!"{← ident} = {← mixNumber};\n")⟩
]

/-- Families that intentionally emit invalid UTF-8 bytes. -/
def isBadUtf8 (name : String) : Bool := name.startsWith "edge_bad_utf8"

/-- The bytes of a case: its family's text, from a seed taken from its name. -/
def generate (f : Family) (size : Nat) : ByteArray :=
  let seed := f.name.foldl (fun h c => h * 31 + c.toNat.toUInt64) 17
  let text := ((f.gen size).run ⟨⟨seed⟩, ""⟩).2.out
  let bytes := text.toUTF8
  match f.name with
  | "edge_bad_utf8"           => bytes.push 0x80 |>.push 0x0A
  | "edge_bad_utf8_overlong"  => bytes.push 0xC0 |>.push 0xAF |>.push 0x0A
  | "edge_bad_utf8_surrogate" => bytes.push 0xED |>.push 0xA0 |>.push 0x80 |>.push 0x0A
  | "edge_bad_utf8_truncated" => bytes.push 0xE4 |>.push 0xB8
  | "edge_bad_utf8_early"     => ("int x = 1;\n".toUTF8.push 0x80 |>.push 0x0A) ++ bytes
  | _ => bytes

end Bench
