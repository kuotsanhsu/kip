module

public import C17.Spec.Grammar

@[expose] public section

/-! # Facts about `Star` and `Plus` -/

/-- A word of `L₁`, then a word of `L₂`: the language of one lexer after another. -/
abbrev Concat {γ} (L₁ L₂ : List γ → Prop) (w : List γ) : Prop := ∃ u v, L₁ u ∧ L₂ v ∧ w = u ++ v

namespace List

/-- The first element of a list is the first of any list it starts. -/
theorem mem_head?_append {γ} {s t : List γ} {c : γ} (h : c ∈ s.head?) : c ∈ (s ++ t).head? :=
  head?_append.trans (congrArg (·.or t.head?) h)

end List

namespace Star

variable {γ} {L L' : List γ → Prop}

theorem single {w} (h : L w) : Star L w := w.append_nil.subst (cons w [] h nil)

theorem append {u v} : Star L u → Star L v → Star L (u ++ v)
  | nil, h => h
  | cons a b ha hb, h => (List.append_assoc ..).symm.subst (cons a (b ++ v) ha (append hb h))

theorem snoc {v w} (hv : Star L v) (hw : L w) : Star L (v ++ w) := append hv (single hw)

theorem flatten (h : ∀ w, L w → Star L' w) {w} : Star L w → Star L' w
  | nil => nil
  | cons u v hu hv => append (h u hu) (flatten h hv)

theorem mono (h : ∀ w, L w → L' w) {w} : Star L w → Star L' w := flatten fun w hw => single (h w hw)

theorem congr (h : ∀ w, L w ↔ L' w) {w} : Star L w ↔ Star L' w :=
  ⟨mono fun w => (h w).mp, mono fun w => (h w).mpr⟩

/-- A word of a left-recursive rule `P: x | P y`, read as `x` then words of `y`. -/
theorem foldl {P : List γ → Prop} (step : ∀ s t, P s → L t → P (s ++ t)) {u v} :
    P u → Star L v → P (u ++ v)
  | h, nil => u.append_nil.symm.subst h
  | h, cons t v ht hv => (List.append_assoc ..).subst (foldl step (step u t h ht) hv)

/-- A nonempty word starts with a word of `L`. -/
theorem uncons {w} : Star L w → w ≠ [] → ∃ u v, L u ∧ Star L v ∧ w = u ++ v
  | cons u v hu hv, _ => ⟨u, v, hu, hv, rfl⟩

/-- If `L` has no empty word, a word of `Star L` starting with `c` starts with a word of `L`
starting with `c`. -/
theorem head (hn : ¬L []) {c w} (h : Star L (c :: w)) :
    ∃ x y, L (c :: x) ∧ Star L y ∧ w = x ++ y :=
  match h.uncons (List.cons_ne_nil c w) with
  | ⟨[], _, hu, _, _⟩ => (hn hu).rec
  | ⟨_ :: x, y, hu, hv, e⟩ => match List.cons.inj e with | ⟨rfl, e⟩ => ⟨x, y, hu, hv, e⟩

theorem single_iff {p : γ → Prop} {w} : Star (Single p) w ↔ ∀ c ∈ w, p c where
  mp := rec nofun fun _ _ ⟨c, hc, e⟩ _ ih d hd =>
    match Eq.subst (motive := fun u => d ∈ u ∨ _) e (List.mem_append.mp hd) with
    | .inl (.head _) => hc
    | .inr hd => ih d hd
  mpr h := match w, h with
    | [], _ => nil
    | c :: w, h => cons [c] w ⟨c, h c (.head w), rfl⟩ (single_iff.mpr fun d hd => h d (.tail c hd))

/-- With no empty word in `L`, the nonempty words of `Star L` are a word of `L` then words of
`L`. -/
theorem cons_iff (hn : ¬L []) {w} :
    (Star L w ∧ w ≠ []) ↔ ∃ u v, L u ∧ Star L v ∧ w = u ++ v where
  mp | ⟨h, hw⟩ => uncons h hw
  mpr h := match w, h with
    | _, ⟨[], _, hu, _, _⟩ => (hn hu).rec
    | _, ⟨_ :: _, v, hu, hv, rfl⟩ => ⟨cons _ v hu hv, List.cons_ne_nil _ _⟩

/-- **What follows a word.** If `L` has no empty word, and no character that continues a word of
`L` starts one (`hd`), then a character that comes right after a word of `Star L` in a longer word
of `Star L` either continues a word of `L` or starts one. -/
theorem follow (hn : ¬L []) (hd : ∀ w c x w', L w → L (w ++ c :: x) → Star L (c :: w') → False)
    {F G : γ → Prop} (hF : ∀ w c x, L w → L (w ++ c :: x) → F c) (hG : ∀ c w, L (c :: w) → G c)
    {c x} : ∀ {w}, Star L w → Star L (w ++ c :: x) → F c ∨ G c
  | _, nil, h => match h.head hn with | ⟨_, _, hc, _⟩ => .inr (hG c _ hc)
  | _, cons u v hu hv, h =>
    match uncons h (List.append_ne_nil_of_right_ne_nil (u ++ v) (x.cons_ne_nil c)) with
    | ⟨u', v', hu', hv', e⟩ =>
      match List.append_eq_append_iff.mp ((List.append_assoc u v (c :: x)).symm.trans e) with
      | .inl ⟨[], _, e₂⟩ => follow hn hd hF hG hv ((e₂.trans (List.nil_append v')).symm.subst hv')
      | .inr ⟨[], _, e₂⟩ => follow hn hd hF hG hv (e₂.subst hv')
      | .inl ⟨d :: a, e₁, e₂⟩ => match v, hv, e₂ with
        | [], _, e₂ => .inl (Eq.subst (motive := F) (List.cons.inj e₂).1.symm
            (hF u d a hu (Eq.subst (motive := L) e₁ hu')))
        | _ :: v, hv, e₂ => (hd u d a v hu (Eq.subst (motive := L) e₁ hu')
            (Eq.subst (motive := fun x => Star L (x :: v)) (List.cons.inj e₂).1 hv)).elim
      | .inr ⟨d :: b, e₁, e₂⟩ => (hd u' d b _ hu' (Eq.subst (motive := L) e₁ hu)
          (Eq.subst (motive := Star L) e₂ hv')).elim

end Star

namespace Concat

variable {γ} {B S P : List γ → Prop} {w : List γ}

/-- A word of `B` alone. -/
theorem base {u} (h : B u) : Concat B (Star S) u := ⟨u, [], h, .nil, u.append_nil.symm⟩

/-- One more word of `S`. -/
theorem snoc {s t} : Concat B (Star S) s → S t → Concat B (Star S) (s ++ t)
  | ⟨u, v, hu, hv, e⟩, ht =>
    ⟨u, v ++ t, hu, hv.snoc ht, (congrArg (· ++ t) e).trans (List.append_assoc ..)⟩

/-- **Left recursion**: a rule `P: B | P S` holds of `B` then words of `S`. -/
theorem foldl (base : ∀ u, B u → P u) (step : ∀ s t, P s → S t → P (s ++ t)) :
    Concat B (Star S) w → P w
  | ⟨u, _, hu, hv, e⟩ => Eq.subst (motive := P) e.symm (hv.foldl step (base u hu))

end Concat

namespace Plus

variable {γ} {L : List γ → Prop} {w : List γ}

theorem iff_star : Plus L w ↔ Concat L (Star L) w where
  mp := rec (fun _ => .base) fun _ _ _ hw ih => ih.snoc hw
  mpr := Concat.foldl single tail

theorem iff_star' (hn : ¬L []) : Plus L w ↔ Star L w ∧ w ≠ [] :=
  iff_star.trans (Star.cons_iff hn).symm

/-- One-character words, as the first and then the characters after it. -/
theorem single_iff {p : γ → Prop} : Plus (Single p) w ↔ Concat (Single p) (∀ c ∈ ·, p c) w :=
  iff_star.trans <| exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_left' Star.single_iff)

end Plus

namespace Opt

/-- An optional character is one or none. -/
theorem single {p : Char → Prop} : ∀ o : Opt p, Single p o ∨ (o : List Char) = []
  | some ⟨c, h⟩ => .inl ⟨c, h, rfl⟩
  | none => .inr rfl

/-- An optional word is one or none. -/
theorem word {L : List Char → Prop} : ∀ o : Opt L, L o ∨ (o : List Char) = []
  | some ⟨_, h⟩ => .inl h
  | none => .inr rfl

/-- One character or none is an optional character. -/
theorem of_single {p : Char → Prop} {w} : Single p w ∨ w = [] → ∃ o : Opt p, w = o
  | .inl ⟨c, h, e⟩ => ⟨some ⟨c, h⟩, e⟩
  | .inr e => ⟨none, e⟩

/-- One word or none is an optional word. -/
theorem of_word {L : List Char → Prop} {w} : L w ∨ w = [] → ∃ o : Opt L, w = o
  | .inl h => ⟨some ⟨w, h⟩, rfl⟩
  | .inr e => ⟨none, e⟩

end Opt
