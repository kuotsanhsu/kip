module

public import C17.Decidable.IntegerConstant
import C17.Theory.IntegerConstant
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

/-! # Lexing integer constants (6.4.4.1)

The grammar of §6.4.4.1p1, read by combinators: a decimal, octal or hexadecimal constant, then an
optional suffix. Each rule's left recursion (*decimal-constant digit*, …) is read as a first
character and then a run, by the `iff_run` theorems of `C17.Theory.IntegerConstant`. -/

public
instance : CharClass NonzeroDigit := ⟨[('1', '9')], fun _ h => ⟨_, .head [], h⟩⟩
public
instance : CharClass IsX := .two 'x' 'X'
public
instance : CharClass UnsignedSuffix := .two 'u' 'U'

namespace FiniteStream.Lexer.integerConstant

public
abbrev decimal := (sat NonzeroDigit).seq (star Digit)
public
abbrev octal := star OctalDigit
public
abbrev hexadecimal := (sat IsX).seq (plus HexadecimalDigit)
/-- A decimal, octal or hexadecimal constant: after `0`, the `x` of a hexadecimal one or the digits
of an octal one. -/
public
abbrev number := ((eq '0').seq (hexadecimal.orElse octal)).orElse decimal

public
abbrev unsigned := sat UnsignedSuffix
public
abbrev long := ((eq 'l').seq (eq 'l').opt).orElse ((eq 'L').seq (eq 'L').opt)
public
abbrev suffix := (unsigned.seq long.opt).orElse (long.seq unsigned.opt).opt

theorem number_iff {n : List Char} : number.Lang n ↔
    DecimalConstant n ∨ OctalConstant n ∨ HexadecimalConstant n where
  mp h := match n, h with
    | _, .inr ⟨_, t, ⟨c, hc, rfl⟩, ht, rfl⟩ =>
      .inl (DecimalConstant.iff_run.mpr ⟨c, t, rfl, hc, ht⟩)
    | _, .inl ⟨_, t, ⟨_, rfl, rfl⟩, .inr ht, rfl⟩ =>
      .inr (.inl (OctalConstant.iff_run.mpr ⟨t, rfl, ht⟩))
    | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩,
        .inl ⟨_, _, ⟨x, hx, rfl⟩, ⟨_, t, ⟨d, hd, rfl⟩, ht, rfl⟩, rfl⟩, rfl⟩ =>
      .inr (.inr (HexadecimalConstant.iff_run.mpr ⟨x, d, t, rfl, hx, hd, ht⟩))
  mpr
    | .inl h => match n, DecimalConstant.iff_run.mp h with
      | _, ⟨c, t, rfl, hc, ht⟩ => .inr ⟨[c], t, ⟨c, hc, rfl⟩, ht, rfl⟩
    | .inr $ .inl h => match n, OctalConstant.iff_run.mp h with
      | _, ⟨t, rfl, ht⟩ => .inl ⟨['0'], t, ⟨_, rfl, rfl⟩, .inr ht, rfl⟩
    | .inr $ .inr h => match n, HexadecimalConstant.iff_run.mp h with
      | _, ⟨x, d, t, rfl, hx, hd, ht⟩ => .inl
        ⟨['0'], _, ⟨_, rfl, rfl⟩, .inl ⟨[x], _, ⟨x, hx, rfl⟩, ⟨[d], t, ⟨d, hd, rfl⟩, ht, rfl⟩, rfl⟩,
          rfl⟩

theorem long_iff {w : List Char} : long.Lang w ↔
    (∃ l, LongSuffix l ∧ w = [l]) ∨ ∃ ll : Char × Char, LongLongSuffix ll ∧ w = ll where
  mp h := match w, h with
    | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩ =>
      .inr ⟨('l', 'l'), ⟨.inl rfl, rfl⟩, rfl⟩
    | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩ => .inl ⟨'l', .inl rfl, rfl⟩
    | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩ =>
      .inr ⟨('L', 'L'), ⟨.inr rfl, rfl⟩, rfl⟩
    | _, .inr ⟨_, _, ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩ => .inl ⟨'L', .inr rfl, rfl⟩
  mpr h := match w, h with
    | _, .inl ⟨_, .inl rfl, rfl⟩ => .inl ⟨['l'], [], ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩
    | _, .inl ⟨_, .inr rfl, rfl⟩ => .inr ⟨['L'], [], ⟨_, rfl, rfl⟩, .inr rfl, rfl⟩
    | _, .inr ⟨(_, _), ⟨.inl rfl, rfl⟩, rfl⟩ =>
      .inl ⟨['l'], ['l'], ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩
    | _, .inr ⟨(_, _), ⟨.inr rfl, rfl⟩, rfl⟩ =>
      .inr ⟨['L'], ['L'], ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, rfl⟩

theorem suffix_iff {s : List Char} : suffix.Lang s ↔ s = [] ∨ IntegerSuffix s where
  mp h := match s, h with
    | _, .inl ⟨_, _, ⟨u, hu, rfl⟩, .inl h, rfl⟩ => .inr (ha hu h)
    | _, .inl ⟨_, _, ⟨u, hu, rfl⟩, .inr rfl, rfl⟩ => .inr (.unsigned_long u hu none)
    | _, .inr $ .inl ⟨_, _, h, .inl ⟨u, hu, rfl⟩, rfl⟩ => .inr (hb (some ⟨u, hu⟩) h)
    | _, .inr $ .inl ⟨_, _, h, .inr rfl, rfl⟩ => .inr (hb none h)
    | _, .inr $ .inr rfl => .inl rfl
  mpr
    | .inl e => .inr $ .inr e
    | .inr $ .unsigned_long u hu o =>
      hc hu $ o.rec (.inr rfl) fun ⟨l, hl⟩ => .inl $ long_iff.mpr $ .inl ⟨l, hl, rfl⟩
    | .inr $ .unsigned_long_long u ll hu hll => hc hu $ .inl $ long_iff.mpr $ .inr ⟨ll, hll, rfl⟩
    | .inr $ .long_unsigned l hl o => hd o $ long_iff.mpr $ .inl ⟨l, hl, rfl⟩
    | .inr $ .long_long_unsigned ll hll o => hd o $ long_iff.mpr $ .inr ⟨ll, hll, rfl⟩
where
  ha {u w} (hu : UnsignedSuffix u) (h : long.Lang w) : IntegerSuffix (u :: w) :=
    match w, long_iff.mp h with
    | _, .inl ⟨l, hl, rfl⟩ => .unsigned_long u hu (some ⟨l, hl⟩)
    | _, .inr ⟨ll, hll, rfl⟩ => .unsigned_long_long u ll hu hll
  hb {w} (o : Opt UnsignedSuffix) (h : long.Lang w) : IntegerSuffix (w ++ o) :=
    match w, long_iff.mp h with
    | _, .inl ⟨l, hl, rfl⟩ => .long_unsigned l hl o
    | _, .inr ⟨ll, hll, rfl⟩ => .long_long_unsigned ll hll o
  hc {u w} (hu : UnsignedSuffix u) (h : long.opt.Lang w) : suffix.Lang (u :: w) :=
    .inl ⟨[u], w, ⟨u, hu, rfl⟩, h, rfl⟩
  hd {w} (o : Opt UnsignedSuffix) (h : long.Lang w) : suffix.Lang (w ++ o) :=
    .inr $ .inl ⟨w, o, h, o.single, rfl⟩

theorem lang (w : List Char) : (number.seq suffix).Lang w ↔ IntegerConstant w where
  mp h := match w, h with
    | _, ⟨u, v, hu, hv, rfl⟩ => match v, suffix_iff.mp hv with
      | _, .inl rfl => ha none (number_iff.mp hu)
      | v, .inr hv => ha (some ⟨v, hv⟩) (number_iff.mp hu)
  mpr
    | .decimal _ h o => hb o (.inl h)
    | .octal _ h o => hb o (.inr (.inl h))
    | .hexadecimal _ h o => hb o (.inr (.inr h))
where
  ha {u} (o : Opt IntegerSuffix) :
      DecimalConstant u ∨ OctalConstant u ∨ HexadecimalConstant u → IntegerConstant (u ++ o)
    | .inl h => .decimal u h o | .inr $ .inl h => .octal u h o | .inr $ .inr h => .hexadecimal u h o
  hb {u} (o : Opt IntegerSuffix)
      (h : DecimalConstant u ∨ OctalConstant u ∨ HexadecimalConstant u) :
      (number.seq suffix).Lang (u ++ o) :=
    ⟨u, o, number_iff.mpr h, suffix_iff.mpr o.word.symm, rfl⟩

end FiniteStream.Lexer.integerConstant

/-- The verified lexer for integer constants. -/
@[inline]
public
def FiniteStream.Lexer.integerConstant : Lexer IntegerConstant :=
  (integerConstant.number.seq integerConstant.suffix).subst integerConstant.lang

/-! ## Decision procedures -/

section
variable {ρ : Type} [FiniteStream ρ Char]

/-- Whether all of `s` is an integer constant. Instances call this rather than
`integerConstant.accepts` because the compiler does not specialize inside an instance body. -/
@[expose, specialize]
public
def IntegerConstant.accepts (s : ρ) : Bool :=
  FiniteStream.Lexer.integerConstant.accepts s

public
instance (s : ρ) : Decidable (IntegerConstant (FiniteStream.toList s)) :=
  decidable_of_iff (IntegerConstant.accepts s) (FiniteStream.Lexer.integerConstant.accepts_iff s)
public
instance : DecidablePred IntegerConstant := fun l =>
  decidable_of_iff (IntegerConstant.accepts l) (FiniteStream.Lexer.integerConstant.accepts_iff l)

end
