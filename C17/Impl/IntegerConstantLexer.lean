module

public import C17.Decidable.IntegerConstant
public import C17.Impl.CharactersLexer
public import C17.Impl.Lexer

@[expose] public section

/-! # Lexing integer constants (6.4.4.1)

The grammar of §6.4.4.1p1, read by combinators: a decimal, octal or hexadecimal constant, then an
optional suffix. Each rule's left recursion (*decimal-constant digit*, …) is read as a first
character and then a run, by the `_iff` theorems below. -/

open FiniteStream

namespace IntegerConstant

theorem decimal_iff {n} : DecimalConstant n ↔
    ∃ a bs, n = a :: bs ∧ NonzeroDigit a ∧ ∀ b ∈ bs, Digit b where
  mp h := h.rec (⟨·, [], rfl, ·, nofun⟩) fun
    | _, d, _, hd, ⟨a, bs, rfl, ha, hbs⟩ => ⟨a, bs ++ [d], rfl, ha,
      List.forall_mem_append.mpr ⟨hbs, List.forall_mem_singleton.mpr hd⟩⟩
  mpr h := match n, h with
    | _, ⟨a, _, rfl, ha, hbs⟩ => (Star.single_iff.mpr hbs).foldl
      (fun | _, _, hs, ⟨_, hd, rfl⟩ => .tail _ _ hs hd) (DecimalConstant.nonzero a ha)

theorem octal_iff {n} : OctalConstant n ↔ ∃ bs, n = '0' :: bs ∧ ∀ b ∈ bs, OctalDigit b where
  mp h := h.rec ⟨[], rfl, nofun⟩ fun
    | _, d, _, hd, ⟨bs, rfl, hbs⟩ =>
      ⟨bs ++ [d], rfl, List.forall_mem_append.mpr ⟨hbs, List.forall_mem_singleton.mpr hd⟩⟩
  mpr h := match n, h with
    | _, ⟨_, rfl, hbs⟩ => (Star.single_iff.mpr hbs).foldl
      (fun | _, _, hs, ⟨_, hd, rfl⟩ => .tail _ _ hs hd) OctalConstant.zero

theorem hexadecimal_iff {n} : HexadecimalConstant n ↔
    ∃ x a bs, n = '0' :: x :: a :: bs ∧ IsX x ∧ HexadecimalDigit a ∧ ∀ b ∈ bs, HexadecimalDigit b
    where
  mp h := h.rec (⟨·, ·, [], rfl, ·, ·, nofun⟩) fun
    | _, d, _, hd, ⟨x, a, bs, rfl, hx, ha, hbs⟩ => ⟨x, a, bs ++ [d], rfl, hx, ha,
      List.forall_mem_append.mpr ⟨hbs, List.forall_mem_singleton.mpr hd⟩⟩
  mpr h := match n, h with
    | _, ⟨x, a, _, rfl, hx, ha, hbs⟩ => (Star.single_iff.mpr hbs).foldl
      (fun | _, _, hs, ⟨_, hd, rfl⟩ => .tail _ _ hs hd) (HexadecimalConstant.head x a hx ha)

end IntegerConstant

/-- The character class of two characters. -/
abbrev charClassTwo (a b : Char) : CharClass (fun c => c = a ∨ c = b) where
  ranges := [(a, a), (b, b)]
  mem
    | _, .inl rfl => ⟨_, .head _, Char.le_refl _, Char.le_refl _⟩
    | _, .inr rfl => ⟨_, .tail _ (.head []), Char.le_refl _, Char.le_refl _⟩

instance : CharClass NonzeroDigit := ⟨[('1', '9')], fun _ h => ⟨_, .head [], h⟩⟩
instance : CharClass IsX := charClassTwo 'x' 'X'
instance : CharClass UnsignedSuffix := charClassTwo 'u' 'U'
instance : CharClass LongSuffix := charClassTwo 'l' 'L'

namespace IntegerConstant
open Lexer

abbrev dec := (sat NonzeroDigit).seq (star Digit)
abbrev oct_tail := star OctalDigit
abbrev hex_tail := (sat IsX).seq (plus HexadecimalDigit)
abbrev number := ((eq '0').seq (hex_tail.orElse oct_tail)).orElse dec

abbrev unsigned := sat UnsignedSuffix
abbrev long := ((eq 'l').seq (eq 'l').opt).orElse ((eq 'L').seq (eq 'L').opt)
abbrev suffix := (unsigned.seq long.opt).orElse (long.seq unsigned.opt).opt

theorem number_iff {n : List Char} : number.Lang n ↔
    DecimalConstant n ∨ OctalConstant n ∨ HexadecimalConstant n where
  mp h := match n, h with
    | _, .inr ⟨_, t, ⟨c, hc, rfl⟩, ht, rfl⟩ => .inl (decimal_iff.mpr ⟨c, t, rfl, hc, ht⟩)
    | _, .inl ⟨_, t, ⟨_, rfl, rfl⟩, .inr ht, rfl⟩ => .inr (.inl (octal_iff.mpr ⟨t, rfl, ht⟩))
    | _, .inl ⟨_, _, ⟨_, rfl, rfl⟩,
        .inl ⟨_, _, ⟨x, hx, rfl⟩, ⟨_, t, ⟨d, hd, rfl⟩, ht, rfl⟩, rfl⟩, rfl⟩ =>
      .inr (.inr (hexadecimal_iff.mpr ⟨x, d, t, rfl, hx, hd, ht⟩))
  mpr
    | .inl h => match n, decimal_iff.mp h with
      | _, ⟨c, t, rfl, hc, ht⟩ => .inr ⟨[c], t, ⟨c, hc, rfl⟩, ht, rfl⟩
    | .inr (.inl h) => match n, octal_iff.mp h with
      | _, ⟨t, rfl, ht⟩ => .inl ⟨['0'], t, ⟨_, rfl, rfl⟩, .inr ht, rfl⟩
    | .inr (.inr h) => match n, hexadecimal_iff.mp h with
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
    | _, .inr (.inl ⟨_, _, h, .inl ⟨u, hu, rfl⟩, rfl⟩) => .inr (hb (some ⟨u, hu⟩) h)
    | _, .inr (.inl ⟨_, _, h, .inr rfl, rfl⟩) => .inr (hb none h)
    | _, .inr (.inr rfl) => .inl rfl
  mpr
    | .inl e => .inr (.inr e)
    | .inr (.unsigned_long u hu o) =>
      hc hu <| o.rec (.inr rfl) fun ⟨l, hl⟩ => .inl <| long_iff.mpr <| .inl ⟨l, hl, rfl⟩
    | .inr (.unsigned_long_long u ll hu hll) => hc hu <| .inl <| long_iff.mpr <| .inr ⟨ll, hll, rfl⟩
    | .inr (.long_unsigned l hl o) => hd o <| long_iff.mpr <| .inl ⟨l, hl, rfl⟩
    | .inr (.long_long_unsigned ll hll o) => hd o <| long_iff.mpr <| .inr ⟨ll, hll, rfl⟩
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
    .inr <| .inl ⟨w, o, h, o.rec (.inr rfl) fun ⟨u, hu⟩ => .inl ⟨u, hu, rfl⟩, rfl⟩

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
    | .inl h => .decimal u h o | .inr (.inl h) => .octal u h o | .inr (.inr h) => .hexadecimal u h o
  hb {u} (o : Opt IntegerSuffix)
      (h : DecimalConstant u ∨ OctalConstant u ∨ HexadecimalConstant u) :
      (number.seq suffix).Lang (u ++ o) :=
    ⟨u, o, number_iff.mpr h, suffix_iff.mpr (o.rec (.inl rfl) fun ⟨_, h⟩ => .inr h), rfl⟩

/-- The verified lexer for integer constants. -/
@[inline] def lex : Lexer IntegerConstant := (number.seq suffix).subst lang

/-- The longest integer constant at `origin`, as a token. -/
@[inline] def lexeme? {ρ} [FiniteStream ρ Char] (origin : ρ) :
    Option (Lexeme IntegerConstant origin) := lex.lexeme? origin

/-- Whether all of `s` is an integer constant. Instances call this rather than `lex.accepts`
because the compiler does not specialize inside an instance body. -/
@[specialize] def accepts {ρ} [FiniteStream ρ Char] (s : ρ) : Bool := lex.accepts s

end IntegerConstant

/-! ## Decision procedures -/

open IntegerConstant in
instance {ρ} [FiniteStream ρ Char] (s : ρ) : Decidable (IntegerConstant (toList s)) :=
  decidable_of_iff (accepts s) (lex.accepts_iff s)
open IntegerConstant in
instance : DecidablePred IntegerConstant := fun l =>
  decidable_of_iff (accepts l) (lex.accepts_iff l)
