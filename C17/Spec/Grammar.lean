instance {α} : Coe (Prod α α) (List α) where
  coe | {fst, snd} => [fst, snd]

/-- An optional part, as in `integer-suffixopt`. -/
def Opt.{u} {α : Type u} (p : α → Prop) : Type u := Option (Subtype p)
instance (p : Char → Prop) : CoeOut (Opt p) (List Char) where
  coe | none => [] | some {val, ..} => [val]
instance (p : List Char → Prop) : CoeOut (Opt p) (List Char) where
  coe | none => [] | some {val, ..} => val

/-- The one-character words of a character class. -/
abbrev Single {γ} (p : γ → Prop) (w : List γ) : Prop := ∃ c, p c ∧ w = [c]

/-- Kleene plus. -/
inductive Plus {γ} (L : List γ → Prop) : List γ → Prop
  | single w : L w → Plus L w
  | tail s w : Plus L s → L w → Plus L (s ++ w)

/-- Kleene star. -/
inductive Star {γ} (L : List γ → Prop) : List γ → Prop
  | nil : Star L []
  | cons u v : L u → Star L v → Star L (u ++ v)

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

/-- A word of a left-recursive rule `P: x | P y`, read as `x` then words of `y`. -/
theorem foldl {P : List γ → Prop} (step : ∀ s t, P s → L t → P (s ++ t)) {u v} :
    P u → Star L v → P (u ++ v)
  | h, nil => u.append_nil.symm.subst h
  | h, cons t v ht hv => (List.append_assoc ..).subst (foldl step (step u t h ht) hv)

/-- A nonempty word starts with a word of `L`. -/
theorem uncons {w} : Star L w → w ≠ [] → ∃ u v, L u ∧ Star L v ∧ w = u ++ v
  | cons u v hu hv, _ => ⟨u, v, hu, hv, rfl⟩

/-- If `L` has no empty word, a word of `Star L` starting with `c` starts with a word of `L` starting
with `c`. -/
theorem head (hn : ¬L []) {c w} (h : Star L (c :: w)) : ∃ x y, L (c :: x) ∧ Star L y ∧ w = x ++ y :=
  match h.uncons (List.cons_ne_nil c w) with
  | ⟨[], _, hu, _, _⟩ => (hn hu).rec
  | ⟨_ :: x, y, hu, hv, e⟩ => match List.cons.inj e with | ⟨rfl, e⟩ => ⟨x, y, hu, hv, e⟩

theorem single_iff {p : γ → Prop} {w} : Star (Single p) w ↔ ∀ c ∈ w, p c where
  mp := rec nofun fun _ _ ⟨c, hc, e⟩ _ ih d hd => match e ▸ List.mem_append.mp hd with
    | .inl (.head _) => hc
    | .inr hd => ih d hd
  mpr h := match w, h with
    | [], _ => nil
    | c :: w, h => cons [c] w ⟨c, h c (.head w), rfl⟩ (single_iff.mpr fun d hd => h d (.tail c hd))

/-- With no empty word in `L`, the nonempty words of `Star L` are a word of `L` then words of `L`. -/
theorem cons_iff (hn : ¬L []) {w} : (Star L w ∧ w ≠ []) ↔ ∃ u v, L u ∧ Star L v ∧ w = u ++ v where
  mp | ⟨h, hw⟩ => uncons h hw
  mpr h := match w, h with
    | _, ⟨[], _, hu, _, _⟩ => (hn hu).rec
    | _, ⟨_ :: _, v, hu, hv, rfl⟩ => ⟨cons _ v hu hv, List.cons_ne_nil _ _⟩

/-- **What follows a word.** If `L` has no empty word, and no character that continues a word of `L`
starts one (`hd`), then a character that comes right after a word of `Star L` in a longer word of
`Star L` either continues a word of `L` or starts one. -/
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
        | [], _, e₂ => .inl ((List.cons.inj e₂).1 ▸ hF u d a hu (e₁ ▸ hu'))
        | _ :: v, hv, e₂ => (hd u d a v hu (e₁ ▸ hu') ((List.cons.inj e₂).1 ▸ hv)).elim
      | .inr ⟨d :: b, e₁, e₂⟩ => (hd u' d b _ hu' (e₁ ▸ hu) (e₂ ▸ hv')).elim

end Star

namespace Plus

variable {γ} {L : List γ → Prop} {w : List γ}

theorem iff_star : Plus L w ↔ ∃ u v, L u ∧ Star L v ∧ w = u ++ v where
  mp := rec
    fun | w, hw => ⟨w, [], hw, .nil, w.append_nil.symm⟩
    fun | _, w, _, hw, ⟨u, v, hu, hv, rfl⟩ => ⟨u, v ++ w, hu, hv.snoc hw, List.append_assoc ..⟩
  mpr h := match w, h with
    | _, ⟨_, _, hu, hv, rfl⟩ => hv.foldl tail (single _ hu)

theorem iff_star' (hn : ¬L []) : Plus L w ↔ Star L w ∧ w ≠ [] :=
  iff_star.trans (Star.cons_iff hn).symm

end Plus
