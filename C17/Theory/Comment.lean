module

public import C17.Spec.Comment
public import C17.Theory.MaxMunch

/-! # Facts about comments

Where a block comment ends: `afterClose` reads to the first `*/`, and the rest of a block comment
after its `/*` is the longest match there (§6.4.9p1). Where there is none, the source ends in a
partial comment (§5.1.1.2p1, phase 3). -/

namespace BlockComment

/-- What follows the first `*/` in `l`, if there is one. -/
@[expose]
public
def afterClose : List Char → Option (List Char)
  | '*' :: '/' :: l => some l
  | _ :: l => afterClose l
  | [] => none

theorem afterClose_cons {c l} (h : ¬(c = '*' ∧ l.head? = some '/')) :
    afterClose (c :: l) = afterClose l :=
  afterClose.eq_2 c l fun _ hc hd => h ⟨hc, congrArg List.head? hd⟩

/-- One character read toward `*/`, where `star` says the one before it was `*`. -/
public
theorem afterClose_step {c l} {star : Bool} (h : ¬(star && c == '/') = true) :
    afterClose ((if star then ['*'] else []) ++ c :: l) =
      afterClose ((if c == '*' then ['*'] else []) ++ l) :=
  have base : afterClose (c :: l) = afterClose ((if c == '*' then ['*'] else []) ++ l) :=
    if hc : c = '*' then by subst hc; rfl
    else (afterClose_cons fun hh => hc hh.1).trans
      (by rw [ite_eq_right (mt beq_iff_eq.mp hc)]; rfl)
  match star, h with
  | false, _ => base
  | true, h => (afterClose_cons fun ⟨_, hd⟩ =>
      h ((Bool.true_and _).trans (beq_iff_eq.mpr (Option.some.inj hd)))).trans base

theorem afterClose_some :
    ∀ {l r}, afterClose l = some r → ∃ s, l = s ++ '*' :: '/' :: r ∧ ¬['*', '/'] <:+: s
  | [], _, h => nomatch h
  | c :: l, r, h =>
    if hc : c = '*' ∧ l.head? = some '/' then
      match c, l, hc, h with
      | _, d :: _, ⟨rfl, hl⟩, h =>
        match d, Option.some.inj hl, h with
        | _, rfl, h => ⟨[], Eq.subst (motive := fun u => '*' :: '/' :: _ = '*' :: '/' :: u)
            (Option.some.inj h) rfl, by simp⟩
    else
      match afterClose_some (Eq.subst (motive := (· = some r)) (afterClose_cons hc) h) with
      | ⟨s, e, hs⟩ => ⟨c :: s, congrArg (c :: ·) e, fun hi =>
          (List.infix_cons_iff.mp hi).elim (fun hp => match s, hp, e with
            | _ :: _, hp, e => hc ⟨(List.cons_prefix_cons.mp hp).1.symm,
                Eq.subst (motive := fun u => u.head? = some '/') e.symm
                  (congrArg some (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hp).2).1.symm)⟩
            | [], hp, _ => nomatch List.prefix_nil.mp (List.cons_prefix_cons.mp hp).2) hs⟩

public
theorem afterClose_of :
    ∀ {s r}, ¬['*', '/'] <:+: s → afterClose (s ++ '*' :: '/' :: r) = some r
  | [], _, _ => rfl
  | c :: s, r, h =>
    (afterClose_cons fun ⟨hc, hd⟩ => match s, hd, h with
      | [], hd, _ => (by decide : ('*' : Char) ≠ '/') (Option.some.inj hd)
      | _ :: _, hd, h => h (List.infix_cons_iff.mpr (.inl (List.cons_prefix_cons.mpr
          ⟨hc.symm,
            List.cons_prefix_cons.mpr ⟨(Option.some.inj hd).symm, List.nil_prefix⟩⟩)))).trans
      (afterClose_of fun hi => h (hi.trans (List.suffix_cons c s).isInfix))

theorem afterClose_isSome {l} : ['*', '/'] <:+: l → (afterClose l).isSome
  | ⟨s, t, e⟩ => Eq.subst (motive := fun u => (afterClose u).isSome = true) e (go t s)
where
  go (t : List Char) : ∀ s, (afterClose (s ++ ['*', '/'] ++ t)).isSome
    | [] => rfl
    | c :: s =>
      if hc : c = '*' ∧ (s ++ ['*', '/'] ++ t).head? = some '/' then
        match c, s, hc with
        | _, [], ⟨rfl, _⟩ => rfl
        | _, d :: _, ⟨rfl, hl⟩ => match d, Option.some.inj hl with | _, rfl => rfl
      else Eq.subst (motive := (Option.isSome · = true)) (afterClose_cons hc).symm (go t s)

/-- What follows `/*` in a block comment: anything without `*/`, then `*/`. -/
public
abbrev Tail (w : List Char) : Prop := ∃ s, w = s ++ ['*', '/'] ∧ ¬['*', '/'] <:+: s

public
theorem iff_tail (w : List Char) :
    BlockComment w ↔ Concat (Single (· = '/')) (Concat (Single (· = '*')) Tail) w where
  mp | ⟨s, e, hs⟩ => ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, rfl, hs⟩, rfl⟩, e⟩
  mpr | ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, _, ⟨_, rfl, rfl⟩, ⟨s, rfl, hs⟩, rfl⟩, e⟩ => ⟨s, e, hs⟩

/-- The rest of a block comment from `l` stops at the first `*/`. -/
public
theorem munch_afterClose_tail (l : List Char) : MaxMunch Tail l (afterClose l) where
  sound r h := match afterClose_some h with
    | ⟨s, e, hs⟩ => ⟨_, ⟨s, rfl, hs⟩, e.trans (List.append_assoc s ['*', '/'] r).symm⟩
  max
    | _, r, ⟨s, rfl, hs⟩, e =>
      ⟨r, Eq.subst (motive := fun u => afterClose u = some r)
        (e.trans (List.append_assoc s ['*', '/'] r)).symm (afterClose_of hs), List.suffix_refl r⟩

/-- The words of `BlockComment` at `/* l` are those that stop at the first `*/`. -/
public
theorem munch_afterClose (l : List Char) :
    MaxMunch BlockComment ('/' :: '*' :: l) (afterClose l) where
  sound r h := match (munch_afterClose_tail l).sound r h with
    | ⟨_, ⟨s, rfl, hs⟩, e⟩ => ⟨_, ⟨s, rfl, hs⟩, congrArg ('/' :: '*' :: ·) e⟩
  max
    | _, r, ⟨s, rfl, hs⟩, e => (munch_afterClose_tail l).max _ r ⟨s, rfl, hs⟩
        (List.cons.inj (List.cons.inj e).2).2

/-- No word of `Tail` continues another. -/
public
theorem Tail.stop {w c x} : Tail w → Tail (w ++ c :: x) → False
  | ⟨s, e, hs⟩, ⟨s', e', hs'⟩ =>
    have :=
      calc s' ++ ['*', '/']
       _ = w ++ c :: x := e'.symm
       _ = s ++ ['*', '/'] ++ c :: x := congrArg (· ++ c :: x) e
       _ = s ++ '*' :: '/' :: c :: x := List.append_assoc s ['*', '/'] (c :: x)
    nomatch (afterClose_of (r := c :: x) hs).symm.trans
      (Eq.subst (motive := fun u => afterClose u = some []) this (afterClose_of hs'))

end BlockComment

/-- If no block comment starts `/*` followed by `l`, it is a partial comment. -/
public
theorem PartialComment.of_none {l} (h : MaxMunch BlockComment ('/' :: '*' :: l) none) :
    PartialComment ('/' :: '*' :: l) :=
  ⟨l, rfl, fun hi => match e : BlockComment.afterClose l, BlockComment.afterClose_isSome hi with
    | some r, _ => match (BlockComment.munch_afterClose l).sound r e with
      | ⟨_, hp, ep⟩ => h.max_none hp ep⟩
