/-! # Grammar notation

A language is a predicate on words, `List γ → Prop`. These are the operations the syntax notation of
the standard (6.1) uses: optional parts, one-character alternatives, and the `-sequence`
nonterminals; and `Star`, for the languages lexers read. -/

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

/-- `x-sequence: x | x-sequence x`: one or more words of `x`. -/
inductive Sequence {γ} (x : List γ → Prop) : List γ → Prop
  | single w : x w → Sequence x w
  | tail s w : Sequence x s → x w → Sequence x (s ++ w)

/-- Zero or more words of `L`, one after another. -/
inductive Star {γ} (L : List γ → Prop) : List γ → Prop
  | nil : Star L []
  | cons {u v} : L u → Star L v → Star L (u ++ v)

namespace Star

variable {γ} {L L' : List γ → Prop}

theorem single {w} (h : L w) : Star L w := List.append_nil w ▸ .cons h .nil

theorem append {u v} : Star L u → Star L v → Star L (u ++ v)
  | .nil, h => h
  | .cons ha hb, h => (List.append_assoc ..).symm ▸ .cons ha (append hb h)

theorem snoc {v w} (hv : Star L v) (hw : L w) : Star L (v ++ w) := hv.append (single hw)

/-- Words of `L'` made of words of `L` -/
theorem flatten (h : ∀ w, L w → Star L' w) {w} : Star L w → Star L' w
  | .nil => .nil
  | .cons hu hv => (h _ hu).append (flatten h hv)

theorem mono (h : ∀ w, L w → L' w) {w} : Star L w → Star L' w := flatten fun w hw => single (h w hw)

/-- A word of a left-recursive rule `P: x | P y`, read as `x` then words of `y`. -/
theorem foldl {P : List γ → Prop} (step : ∀ s t, P s → L t → P (s ++ t)) {u v} :
    P u → Star L v → P (u ++ v)
  | h, .nil => (List.append_nil u).symm ▸ h
  | h, .cons ht hv => List.append_assoc .. ▸ foldl step (step _ _ h ht) hv

/-- A nonempty word starts with a word of `L`. -/
theorem uncons {w} : Star L w → w ≠ [] → ∃ u v, L u ∧ Star L v ∧ w = u ++ v
  | .nil, h => absurd rfl h
  | .cons hu hv, _ => ⟨_, _, hu, hv, rfl⟩

/-- If `L` has no empty word, a word of `Star L` starting with `c` starts with a word of `L` starting
with `c`. -/
theorem head (hn : ¬L []) {c w} (h : Star L (c :: w)) : ∃ x y, L (c :: x) ∧ Star L y ∧ w = x ++ y :=
  match h.uncons (List.cons_ne_nil c w) with
  | ⟨[], _, hu, _, _⟩ => absurd hu hn
  | ⟨_ :: x, y, hu, hv, e⟩ => match List.cons.inj e with | ⟨rfl, e⟩ => ⟨x, y, hu, hv, e⟩

theorem single_iff {p : γ → Prop} {w} : Star (Single p) w ↔ ∀ c ∈ w, p c where
  mp h := h.rec nofun fun ⟨c, hc, e⟩ _ ih d hd => match (e ▸ List.mem_append.mp hd : d ∈ [c] ∨ _) with
    | .inl (.head _) => hc
    | .inr hd => ih d hd
  mpr h := match w, h with
    | [], _ => .nil
    | c :: w, h => .cons (u := [c]) ⟨c, h c (.head w), rfl⟩ (single_iff.mpr fun d hd => h d (.tail c hd))

/-- With no empty word in `L`, the nonempty words of `Star L` are a word of `L` then words of `L`. -/
theorem cons_iff (hn : ¬L []) {w} : (Star L w ∧ w ≠ []) ↔ ∃ u v, L u ∧ Star L v ∧ w = u ++ v where
  mp | ⟨h, hw⟩ => h.uncons hw
  mpr h := match w, h with
    | _, ⟨[], _, hu, _, _⟩ => absurd hu hn
    | _, ⟨_ :: _, _, hu, hv, rfl⟩ => ⟨.cons hu hv, List.cons_ne_nil _ _⟩

/-- **What follows a word.** If `L` has no empty word, and no character that continues a word of `L`
starts one (`hd`), then a character that comes right after a word of `Star L` in a longer word of
`Star L` either continues a word of `L` or starts one. -/
theorem follow (hn : ¬L []) (hd : ∀ w c x w', L w → L (w ++ c :: x) → Star L (c :: w') → False)
    {F G : γ → Prop} (hF : ∀ w c x, L w → L (w ++ c :: x) → F c) (hG : ∀ c w, L (c :: w) → G c)
    {c x} : ∀ {w}, Star L w → Star L (w ++ c :: x) → F c ∨ G c
  | _, .nil, h => match h.head hn with | ⟨_, _, hc, _⟩ => .inr (hG c _ hc)
  | _, @Star.cons _ _ u v hu hv, h =>
    match h.uncons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c x)) with
    | ⟨u', v', hu', hv', e⟩ =>
      match List.append_eq_append_iff.mp ((List.append_assoc u v (c :: x)).symm.trans e) with
      | .inl ⟨[], _, e₂⟩ => follow hn hd hF hG hv ((e₂.trans (List.nil_append v')).symm ▸ hv')
      | .inr ⟨[], _, e₂⟩ => follow hn hd hF hG hv ((e₂ : v' = _) ▸ hv')
      | .inl ⟨d :: a, e₁, e₂⟩ => match v, hv, e₂ with
        | [], _, e₂ => .inl ((List.cons.inj e₂).1 ▸ hF u d a hu (e₁ ▸ hu'))
        | _ :: v, hv, e₂ => (hd u d a v hu (e₁ ▸ hu') ((List.cons.inj e₂).1 ▸ hv)).elim
      | .inr ⟨d :: b, e₁, e₂⟩ => (hd u' d b _ hu' (e₁ ▸ hu) (e₂ ▸ hv')).elim

end Star

namespace Sequence

variable {γ} {x : List γ → Prop} {w : List γ}

/-- The left-recursive `x-sequence`, read as one `x` then zero or more. -/
theorem iff_star : Sequence x w ↔ ∃ u v, x u ∧ Star x v ∧ w = u ++ v where
  mp h := h.rec (fun w hw => ⟨w, [], hw, .nil, (List.append_nil w).symm⟩)
    fun _ _ _ hw ⟨u, v, hu, hv, e⟩ => ⟨u, v ++ _, hu, hv.snoc hw, e ▸ List.append_assoc ..⟩
  mpr h := match w, h with
    | _, ⟨_, _, hu, hv, rfl⟩ => Star.foldl (fun _ _ => .tail _ _) (.single _ hu) hv

theorem iff_star' (hn : ¬x []) : Sequence x w ↔ Star x w ∧ w ≠ [] :=
  iff_star.trans (Star.cons_iff hn).symm

end Sequence
