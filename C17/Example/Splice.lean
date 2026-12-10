import C17.Theory.Splice

/-! # Examples: splices -/

-- 6.4.9p3, EXAMPLE: `//\` and a new-line continue a line comment
#guard splices "//\\\ni(); // part of a two-line comment".toList =
  "//i(); // part of a two-line comment".toList
-- consecutive splices, and a backslash that ends the input
#guard splices "a\\\n\\\nb\\".toList = "ab\\".toList
