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

theorem number_iff {n : List Char} : number.Lang n ↔ DecimalConstant n ∨ OctalConstant n ∨ HexadecimalConstant n where
  mp
    | .inr h                       => .inl $ DecimalConstant.iff_run.mpr h
    | .inl ⟨u, v, hu, .inr hv, e⟩ => .inr $ .inl $ OctalConstant.iff_run.mpr ⟨u, v, hu, hv, e⟩
    | .inl ⟨u, v, hu, .inl hv, e⟩ => .inr $ .inr $ HexadecimalConstant.iff_run.mpr ⟨u, v, hu, hv, e⟩
  mpr
    | .inl h        => .inr $ DecimalConstant.iff_run.mp h
    | .inr $ .inl h => let ⟨u, v, hu, hv, e⟩ := OctalConstant.iff_run.mp h; .inl ⟨u, v, hu, .inr hv, e⟩
    | .inr $ .inr h => let ⟨u, v, hu, hv, e⟩ := HexadecimalConstant.iff_run.mp h; .inl ⟨u, v, hu, .inl hv, e⟩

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

theorem suffix_iff {s : List Char} : suffix.Lang s ↔ IntegerSuffix s ∨ s = [] where
  mp h := match s, h with
    | _, .inl ⟨_, _, ⟨u, hu, rfl⟩, .inl h, rfl⟩        => .inl (ha hu h)
    | _, .inl ⟨_, _, ⟨u, hu, rfl⟩, .inr rfl, rfl⟩      => .inl (.unsigned_long u hu none)
    | _, .inr $ .inl ⟨_, _, h, .inl ⟨u, hu, rfl⟩, rfl⟩ => .inl (hb (some ⟨u, hu⟩) h)
    | _, .inr $ .inl ⟨_, _, h, .inr rfl, rfl⟩          => .inl (hb none h)
    | _, .inr $ .inr e                                 => .inr e
  mpr
    | .inl $ .unsigned_long u hu o =>
      hc hu $ o.rec (.inr rfl) fun ⟨l, hl⟩ => .inl $ long_iff.mpr $ .inl ⟨l, hl, rfl⟩
    | .inl $ .unsigned_long_long u ll hu hll => hc hu $ .inl $ long_iff.mpr $ .inr ⟨ll, hll, rfl⟩
    | .inl $ .long_unsigned l hl o => hd o $ long_iff.mpr $ .inl ⟨l, hl, rfl⟩
    | .inl $ .long_long_unsigned ll hll o => hd o $ long_iff.mpr $ .inr ⟨ll, hll, rfl⟩
    | .inr e => .inr $ .inr e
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
  mp | ⟨u, v, hu, hv, e⟩ => let ⟨o, ho⟩ := Opt.of_word (suffix_iff.mp hv); e ▸ ho ▸ ha o (number_iff.mp hu)
  mpr
    | .decimal _ h o     => hb o $ .inl h
    | .octal _ h o       => hb o $ .inr $ .inl h
    | .hexadecimal _ h o => hb o $ .inr $ .inr h
where
  ha {u} (o : Opt IntegerSuffix) : DecimalConstant u ∨ OctalConstant u ∨ HexadecimalConstant u → IntegerConstant (u ++ o)
    | .inl h => .decimal u h o | .inr $ .inl h => .octal u h o | .inr $ .inr h => .hexadecimal u h o
  hb {u} (o : Opt IntegerSuffix) (h : DecimalConstant u ∨ OctalConstant u ∨ HexadecimalConstant u) :
      (number.seq suffix).Lang (u ++ o) :=
    ⟨u, o, number_iff.mpr h, suffix_iff.mpr o.word, rfl⟩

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
