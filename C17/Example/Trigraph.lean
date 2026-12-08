import C17.Spec.Trigraph

/-! # Examples: trigraphs -/

-- 5.2.1.1p2, EXAMPLE 1
#guard trigraphs "??=define arraycheck(a, b) a??(b??) ??!??! b??(a??)".toList =
  "#define arraycheck(a, b) a[b] || b[a]".toList
-- 5.2.1.1p3, EXAMPLE 2: `???/` is `?` and then the trigraph sequence `??/`
#guard trigraphs "printf(\"Eh???/n\");".toList = "printf(\"Eh?\\n\");".toList
