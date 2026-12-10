module

public import C17.Theory.MaxMunch
public import C17.Impl.CharSet
public import C17.Impl.FiniteStream
public import C17.Impl.Trie

@[expose] public section

/-! # Verified lexers

A lexer for a language `L` steps past the longest prefix in `L`, with a proof. Lexers are built
from combinators that check, through what can start and continue the words of each part, that
greedy matching still finds the longest prefix. -/

open FiniteStream

/-! ## Lexemes -/

namespace FiniteStream

variable {ρ γ} [FiniteStream ρ γ]

/-- The lexeme of `L` at `origin`: the longest prefix in `L`, given by the position just past it. -/
structure Lexeme (L : List γ → Prop) (origin : ρ) extends Pos origin where
  longest : MaxMunch L (toList origin) (some (toList after))

namespace Lexeme

variable {L : List γ → Prop} {origin : ρ}

/-- The characters of the lexeme: its spelling. -/
abbrev text (t : Lexeme L origin) : List γ := (toList origin).take t.offset

theorem take_offset (t : Lexeme L origin) : L t.text :=
  t.longest.sound_some.elim fun _ ⟨hp, e⟩ => (congrArg L <| List.append_cancel_right <| e.symm.trans <|
    (List.take_append_drop ..).symm.trans (congrArg (_ ++ ·) t.drop_offset)).mp hp

theorem le_offset (t : Lexeme L origin) {k : Nat} (hk : k ≤ (toList origin).length)
    (h : L ((toList origin).take k)) : k ≤ t.offset :=
  Nat.le_of_sub_le_sub_left hk <|
  calc (toList origin).length - t.offset
    _ = (toList t.after).length := List.length_drop.symm.trans (congrArg List.length t.drop_offset)
    _ ≤ ((toList origin).drop k).length :=
      (t.longest.max_some h (List.take_append_drop ..).symm).length_le
    _ = (toList origin).length - k := List.length_drop

/-- The lexeme, then what follows it: all of `origin`. -/
theorem text_append (t : Lexeme L origin) : t.text ++ toList t.after = toList origin :=
  t.drop_offset ▸ List.take_append_drop ..

/-- The characters of the lexeme, read from `origin` again. -/
@[inline] def read (t : Lexeme L origin) : List γ := FiniteStream.read origin t.offset

theorem read_eq (t : Lexeme L origin) : t.read = t.text := FiniteStream.read_eq origin t.offset

/-- Whether a character of the lexeme satisfies `f`, read from `origin` again, nothing built. -/
@[inline] def any (t : Lexeme L origin) (f : γ → Bool) : Bool := FiniteStream.any origin f t.offset

theorem any_eq (t : Lexeme L origin) (f : γ → Bool) : t.any f = t.text.any f :=
  (FiniteStream.any_eq origin f t.offset).trans (congrArg (List.any · f) (FiniteStream.read_eq ..))

/-- Lexemes are unique: `L` and `origin` determine the offset. -/
theorem offset_eq (t u : Lexeme L origin) : t.offset = u.offset :=
  Nat.le_antisymm (u.le_offset t.offset_le t.take_offset) (t.le_offset u.offset_le u.take_offset)

/-- **Lexemes are unique**: `L` and `origin` determine the lexeme, position and all, so any code that
finds one finds the same as any other (`Pos.ext`). -/
instance : Subsingleton (Lexeme L origin) where
  allEq t u := by
    obtain ⟨p, _⟩ := t; obtain ⟨q, _⟩ := u
    cases Pos.ext (offset_eq ⟨p, ‹_›⟩ ⟨q, ‹_›⟩); rfl

end Lexeme

namespace Pos

variable {L₁ L₂ : List γ → Prop} {origin : ρ}

theorem munch_longer {a b : Option (Pos origin)} (h₁ : MaxMunch L₁ (toList origin) (a.map toList))
    (h₂ : MaxMunch L₂ (toList origin) (b.map toList)) :
    MaxMunch (fun w => L₁ w ∨ L₂ w) (toList origin) ((longer a b).map toList) :=
  match a, b, h₁, h₂ with
  | none, _, h₁, h₂ => h₁.or h₂ (fun _ => .inr) nofun (⟨·, ·, List.suffix_refl _⟩)
  | some _, none, h₁, h₂ => h₁.or h₂ (fun _ => .inl) (⟨·, ·, List.suffix_refl _⟩) nofun
  | some p, some q, h₁, h₂ =>
    if h : q.offset ≤ p.offset then
      show MaxMunch _ _ (some (toList (if _ then p else q))) from (ite_eq_left h).symm ▸
      h₁.or h₂ (fun _ => .inl) (⟨·, ·, List.suffix_refl _⟩) fun | _, rfl => ⟨_, rfl, suffix_of_le h⟩
    else
      show MaxMunch _ _ (some (toList (if _ then p else q))) from (ite_eq_right h).symm ▸
      h₁.or h₂ (fun _ => .inr) (fun | _, rfl => ⟨_, rfl, suffix_of_le (Nat.le_of_not_le h)⟩)
        (⟨·, ·, List.suffix_refl _⟩)

end Pos

end FiniteStream

/-! ## Words of a trie -/

namespace Trie

variable {ρ : Type} [FiniteStream ρ Char]

/-- The longest prefix of `s` in `t`. Not tail recursive: meant for short words. -/
@[specialize] def run (t : Trie) (s : ρ) : Option ρ :=
  (match _h : next? s with
   | some (c, s') => match t.next c with
     | some t' => run t' s'
     | none => none
   | none => none).or (bif t.accept then some s else none)
termination_by (toList s).length
decreasing_by exact length_lt _h

theorem munch_run (t : Trie) (s : ρ) :
    MaxMunch (t.contains · = true) (toList s) ((t.run s).map toList) := by
  rw [run, Option.map_or, Bool.apply_cond (Option.map toList), Option.map_some, Option.map_none]
  split
  next c s' h =>
    rw [(toList_eq s).trans (h.symm.rec rfl)]
    split
    next t' ht => exact (munch_run t' s').cons (fun w => by simp [contains, ht]) .rfl
    next ht => exact MaxMunch.empty.cons (fun w => by simp [contains, ht]) .rfl
  next h => rw [next?_eq_none.mp h]; exact MaxMunch.nil .rfl
termination_by (toList s).length
decreasing_by exact length_lt ‹_›

end Trie

/-! ## Lexers -/

/-- A lexer for `L`: code that steps past the longest prefix in `L`, its proof, and what can start
and continue a word of `L`, to check that lexers compose without losing longest match. -/
structure Lexer (L : List Char → Prop) where
  run {ρ : Type} [FiniteStream ρ Char] : ρ → Option ρ
  munch {ρ : Type} [FiniteStream ρ Char] (s : ρ) : MaxMunch L (toList s) ((run s).map toList)
  nullable : Bool
  first : CharSet
  follow : CharSet
  nullable_ok : L [] → nullable
  first_ok {c w} : L (c :: w) → first.Mem c
  follow_ok w c x : L w → L (w ++ c :: x) → follow.Mem c

namespace Lexer
variable {L L₁ L₂ : List Char → Prop}

theorem not_nil (f : Lexer L) (hn : f.nullable = false) : ¬L [] :=
  fun h => nomatch hn.symm.trans (f.nullable_ok h)

/-- A lexer that cannot match the empty word moves forward. -/
theorem shorter (f : Lexer L) (hn : f.nullable = false) {ρ} [FiniteStream ρ Char] {s t : ρ}
    (h : f.run s = some t) : (toList t).length < (toList s).length :=
  match f.run s, f.munch s, h with
  | _, m, rfl => match m.sound_some with
    | ⟨[], hp, _⟩ => absurd hp (f.not_nil hn)
    | ⟨_ :: p, _, e⟩ => Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (List.suffix_append p _).length_le)
      (congrArg List.length e).symm

/-- One character satisfying `p`. -/
@[inline] def sat (p : Char → Prop) [DecidablePred p] [CharClass p] : Lexer (Single p) where
  run s := match next? s with
    | some (c, t) => if p c then some t else none
    | none => none
  munch s := match next? s, toList_eq s with
    | none, e => ⟨nofun, fun | _, _, ⟨_, _, rfl⟩, e' => nomatch e.symm.trans e'⟩
    | some (c, t), e => show MaxMunch _ _ ((if p c then some t else none).map toList) from
      if hc : p c then (ite_eq_left hc).symm ▸
        ⟨fun | _, rfl => ⟨[c], ⟨c, hc, rfl⟩, e⟩,
          fun | _, _, ⟨_, _, rfl⟩, e' => ⟨_, rfl, [], (List.cons.inj (e.symm.trans e')).2⟩⟩
      else (ite_eq_right hc).symm ▸
        ⟨nofun, fun | _, _, ⟨_, hd, rfl⟩, e' => (hc ((List.cons.inj (e.symm.trans e')).1 ▸ hd)).elim⟩
  nullable := false
  first := CharClass.ranges p
  follow := []
  nullable_ok := nofun
  first_ok | ⟨_, hd, e⟩ => (List.cons.inj e).1 ▸ CharClass.mem _ hd
  follow_ok | _, _, _, ⟨_, _, rfl⟩, ⟨_, _, e⟩ => nomatch e

/-- The empty word. -/
@[inline] def eps : Lexer (· = []) where
  run s := some s
  munch _ := ⟨fun | _, rfl => ⟨[], rfl, rfl⟩, fun | _, _, rfl, e => ⟨_, rfl, [], e⟩⟩
  nullable := true
  first := []
  follow := []
  nullable_ok _ := rfl
  first_ok := nofun
  follow_ok | _, _, _, rfl => nofun

/-- `f`, or else `g`. Longest match is kept when `f` cannot match the empty word and no
character can start both. -/
@[inline] def orElse (f : Lexer L₁) (g : Lexer L₂) (hn : f.nullable = false := by decide)
    (hd : f.first.Disjoint g.first := by decide) : Lexer fun w => L₁ w ∨ L₂ w where
  run s := f.run s <|> g.run s
  munch s := MaxMunch.orElse toList (f.munch s) (g.munch s) (f.not_nil hn)
    (fun _ _ _ h₁ h₂ => CharSet.Disjoint.elim hd (f.first_ok h₁) (g.first_ok h₂))
  nullable := g.nullable
  first := f.first ++ g.first
  follow := f.follow ++ g.follow ++ if g.nullable then f.first else []
  nullable_ok
    | .inl h => absurd h (f.not_nil hn)
    | .inr h => g.nullable_ok h
  first_ok
    | .inl h => CharSet.mem_append.mpr (.inl (f.first_ok h))
    | .inr h => CharSet.mem_append.mpr (.inr (g.first_ok h))
  follow_ok
    | w, c, x, .inl h, .inl h' =>
      CharSet.mem_append.mpr (.inl (CharSet.mem_append.mpr (.inl (f.follow_ok w c x h h'))))
    | [], _, _, .inl h, .inr _ => absurd h (f.not_nil hn)
    | _ :: _, _, _, .inl h, .inr h' => (CharSet.Disjoint.elim hd (f.first_ok h) (g.first_ok h')).elim
    | [], _, _, .inr h, .inl h' =>
      CharSet.mem_append.mpr (.inr ((g.nullable_ok h).symm ▸ f.first_ok h'))
    | _ :: _, _, _, .inr h, .inl h' => (CharSet.Disjoint.elim hd (f.first_ok h') (g.first_ok h)).elim
    | w, c, x, .inr h, .inr h' =>
      CharSet.mem_append.mpr (.inl (CharSet.mem_append.mpr (.inr (g.follow_ok w c x h h'))))

/-- `f`, then `g`. Longest match is kept when no character that can continue a word of `f` can
start a word of `g`. -/
@[inline] def seq (f : Lexer L₁) (g : Lexer L₂) (hd : f.follow.Disjoint g.first := by decide) :
    Lexer fun w => ∃ u v, L₁ u ∧ L₂ v ∧ w = u ++ v where
  run s := (f.run s).bind g.run
  munch s := MaxMunch.seq
    (fun w c x _ h₁ h₂ h₃ => CharSet.Disjoint.elim hd (f.follow_ok w c x h₁ h₂) (g.first_ok h₃))
    toList toList (f.munch s) g.munch
  nullable := f.nullable && g.nullable
  first := f.first ++ if f.nullable then g.first else []
  follow := g.follow ++ if g.nullable then f.follow else []
  nullable_ok | ⟨[], [], hu, hv, _⟩ => Bool.and_eq_true_iff.mpr ⟨f.nullable_ok hu, g.nullable_ok hv⟩
  first_ok
    | ⟨[], _, hu, hv, rfl⟩ => CharSet.mem_append.mpr (.inr ((f.nullable_ok hu).symm ▸ g.first_ok hv))
    | ⟨_ :: _, _, hu, _, e⟩ => CharSet.mem_append.mpr (.inl ((List.cons.inj e).1 ▸ f.first_ok hu))
  follow_ok
    | _, c, x, ⟨u, v, hu, hv, rfl⟩, ⟨u', _, hu', hv', e⟩ =>
      match List.append_eq_append_iff.mp ((List.append_assoc u v (c :: x)).symm.trans e) with
      | .inl ⟨[], _, e₂⟩ => CharSet.mem_append.mpr (.inl (g.follow_ok v c x hv (e₂ ▸ hv')))
      | .inl ⟨d :: a, e₁, e₂⟩ =>
        have hfd := f.follow_ok u d a hu (e₁ ▸ hu')
        match v, hv, e₂ with
        | [], hv, e₂ => CharSet.mem_append.mpr (.inr ((g.nullable_ok hv).symm ▸ (List.cons.inj e₂).1 ▸ hfd))
        | _ :: _, hv, e₂ => (CharSet.Disjoint.elim hd hfd ((List.cons.inj e₂).1 ▸ g.first_ok hv)).elim
      | .inr ⟨[], _, e₂⟩ => CharSet.mem_append.mpr (.inl (g.follow_ok v c x hv (e₂ ▸ hv')))
      | .inr ⟨d :: a, e₁, e₂⟩ =>
        (CharSet.Disjoint.elim hd (f.follow_ok u' d a hu' (e₁ ▸ hu)) (g.first_ok (e₂ ▸ hv'))).elim

/-- Under the conditions of `many`, no character that continues a word of `f` starts a word of
`Star L`. -/
theorem follow_star (f : Lexer L) (hn : f.nullable = false) (hd : f.follow.Disjoint f.first)
    (w c x w') (h₁ : L w) (h₂ : L (w ++ c :: x)) (h₃ : Star L (c :: w')) : False :=
  match h₃.head (f.not_nil hn) with
  | ⟨_, _, hc, _⟩ => CharSet.Disjoint.elim hd (f.follow_ok w c x h₁ h₂) (f.first_ok hc)

/-- Zero or more words of `f`, read greedily. Longest match is kept when `f` cannot match the empty
word and no character that can continue a word of `f` can start one. -/
@[inline] def many (f : Lexer L) (hn : f.nullable = false := by decide)
    (hd : f.follow.Disjoint f.first := by decide) : Lexer (Star L) where
  run s := some (iterate f.run (fun _ _ => f.shorter hn) s)
  munch := iterate.induct_unfolding f.run (fun _ _ => f.shorter hn)
    (fun s r => MaxMunch (Star L) (toList s) (some (toList r)))
    (fun s _ e ih => (e ▸ f.munch s).star (f.follow_star hn hd) ih)
    (fun s e => (e ▸ f.munch s).star_none)
  nullable := true
  first := f.first
  follow := f.follow ++ f.first
  nullable_ok _ := rfl
  first_ok h := match h.head (f.not_nil hn) with | ⟨_, _, hc, _⟩ => f.first_ok hc
  follow_ok _ _ _ h h' := CharSet.mem_append.mpr <|
    Star.follow (f.not_nil hn) (f.follow_star hn hd) (f.follow_ok) (fun _ _ => f.first_ok) h h'

/-- The language `f` lexes. -/
abbrev Lang (_ : Lexer L) : List Char → Prop := L

/-- The same lexer, for an equivalent language. -/
@[inline] def subst (f : Lexer L₁) (h : ∀ w, L₁ w ↔ L₂ w) : Lexer L₂ :=
  have e : L₁ = L₂ := funext fun w => propext (h w)
  { f with
    munch := e.rec f.munch
    nullable_ok := e.rec f.nullable_ok
    first_ok := e.rec f.first_ok
    follow_ok := e.rec f.follow_ok
  }

/-- The longest run of characters satisfying `p`. -/
@[inline] def star (p : Char → Prop) [DecidablePred p] [CharClass p] : Lexer fun w => ∀ c ∈ w, p c :=
  (many (sat p) rfl rfl).subst fun _ => Star.single_iff

abbrev opt (f : Lexer L) (hn : f.nullable = false := by decide) :=
  f.orElse eps hn (List.all_eq_true.mpr fun _ _ => rfl)

abbrev plus (p : Char → Prop) [DecidablePred p] [CharClass p] := (sat p).seq (star p) rfl

abbrev eq (c : Char) := sat (· = c)

/-- The longer of the matches of `f` and `g`, or `f`'s on a tie: longest match with no side
conditions, at the cost of counting characters to compare the two. What can follow a word is
forgotten, so `longest` is for the last step of a lexer. -/
@[inline] def longest (f : Lexer L₁) (g : Lexer L₂) : Lexer fun w => L₁ w ∨ L₂ w where
  run s := (Pos.longer (f.run (Pos.startPos s)) (g.run (Pos.startPos s))).map (·.after)
  munch s := (congrArg (MaxMunch _ _) (Option.map_map ..)).mpr
    (Pos.munch_longer (f.munch (Pos.startPos s)) (g.munch (Pos.startPos s)))
  nullable := f.nullable || g.nullable
  first := f.first ++ g.first
  follow := CharSet.univ
  nullable_ok
    | .inl h => Bool.or_eq_true_iff.mpr (.inl (f.nullable_ok h))
    | .inr h => Bool.or_eq_true_iff.mpr (.inr (g.nullable_ok h))
  first_ok
    | .inl h => CharSet.mem_append.mpr (.inl (f.first_ok h))
    | .inr h => CharSet.mem_append.mpr (.inr (g.first_ok h))
  follow_ok _ c _ _ _ := CharSet.mem_univ c

/-- The longest of the words `ws`, as in a "one of" rule, read with their trie `t`: pass a
top-level constant for `t`, so the trie is built once. -/
@[inline] def oneOf (ws : List (List Char)) (t : Trie := .ofList ws) (ht : t = .ofList ws := by rfl) :
    Lexer (· ∈ ws) where
  run := t.run
  munch s := (funext fun w => propext (ht ▸ Trie.contains_ofList ws w) :
    (fun w => t.contains w = true) = (· ∈ ws)) ▸ Trie.munch_run _ s
  nullable := ws.contains []
  first := ws.filterMap fun w => w.head?.map fun c => (c, c)
  follow := ws.flatten.map fun c => (c, c)
  nullable_ok h := List.elem_iff.mpr h
  first_ok h := ⟨_, List.mem_filterMap.mpr ⟨_, h, rfl⟩, Char.le_refl _, Char.le_refl _⟩
  follow_ok w _ x _ h :=
    ⟨_, List.mem_map_of_mem (List.mem_flatten_of_mem h (List.mem_append_right w (.head x))),
      Char.le_refl _, Char.le_refl _⟩

/-! ### Lexemes and decisions -/

variable {ρ : Type} [FiniteStream ρ Char]

/-- The lexeme of `L` at `origin`, if there is one. -/
@[inline] def lexeme? (f : Lexer L) (origin : ρ) : Option (Lexeme L origin) :=
  (f.run (Pos.startPos origin)).pmap Lexeme.mk fun _ h =>
    match f.run (Pos.startPos origin), f.munch (Pos.startPos origin), h with | _, m, rfl => m

/-- `lexeme?` finds nothing only when no prefix at `origin` is a word of `L`. -/
theorem lexeme?_eq_none (f : Lexer L) (origin : ρ) (h : f.lexeme? origin = none) :
    MaxMunch L (toList origin) none :=
  match f.run (Pos.startPos origin), f.munch (Pos.startPos origin), Option.pmap_eq_none_iff.mp h with
  | _, m, rfl => m

/-- The lexeme of a lexer whose language has the empty word: there always is one. -/
@[inline] def lexemeOfEmpty (f : Lexer L) (h : L []) (origin : ρ) : Lexeme L origin :=
  match e : f.lexeme? origin with
  | some t => t
  | none => ((f.lexeme?_eq_none origin e).max_none h rfl).elim

/-- **Longest match.** If the first `k` characters at `origin` are a word of `L`, `lexeme?` returns a
lexeme, and by `Lexeme.le_offset` it covers at least those `k` characters. -/
theorem lexeme?_longest (f : Lexer L) (origin : ρ) {k : Nat} (hk : k ≤ (toList origin).length)
    (h : L ((toList origin).take k)) : ∃ t ∈ f.lexeme? origin, k ≤ t.offset :=
  match ht : f.lexeme? origin with
  | some t => ⟨t, rfl, t.le_offset hk h⟩
  | none => ((f.lexeme?_eq_none origin ht).max_none h (List.take_append_drop k _).symm).elim

/-- Whether all of `s` is a word of `L`. -/
@[inline] def accepts (f : Lexer L) (s : ρ) : Bool :=
  match f.run s with
  | some t => (next? t).isNone
  | none => false

theorem accepts_iff (f : Lexer L) (s : ρ) : f.accepts s ↔ L (toList s) :=
  show (match f.run s with | some t => (next? t).isNone | none => false) = true ↔ _ from
  match f.run s, f.munch s with
  | some _, m => ⟨fun hn => m.sound_some.elim fun p ⟨hp, e⟩ =>
      (e.trans <| (congrArg (p ++ ·) (next?_eq_none.mp (Option.isNone_iff_eq_none.mp hn))).trans
        (List.append_nil p)) ▸ hp,
    fun hp => Option.isNone_iff_eq_none.mpr <| next?_eq_none.mpr <|
      List.suffix_nil.mp (m.max_some hp (List.append_nil _).symm)⟩
  | none, m => ⟨nofun, fun hp => (m.max_none hp (List.append_nil _).symm).elim⟩

end Lexer
