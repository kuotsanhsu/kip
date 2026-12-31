module

public import C17.Spec.MaxMunch
public import C17.Theory.Grammar

/-! # Facts about longest matches

How longest matches (§6.4p4) of languages combine: of a single word, of a choice between two
languages, of one language after another, and of repetition. The lexers of `C17.Impl.Lexer` carry
these facts as their proofs. -/

namespace MaxMunch

variable {γ} {L L' L₁ L₂ : List γ → Prop} {l p r r₁ : List γ}

public
theorem sound_some (h : MaxMunch L l (some r)) : ∃ p, L p ∧ l = p ++ r := h.sound r rfl

public
theorem max_some (h : MaxMunch L l (some r)) (hp : L p) {r'} (e : l = p ++ r') : r <:+ r' :=
  match h.max _ _ hp e with | ⟨_, rfl, h⟩ => h

public
theorem max_none (h : MaxMunch L l none) (hp : L p) (e : l = p ++ r) : False :=
  match h.max _ _ hp e with | ⟨_, h, _⟩ => nomatch h

public
theorem suffix (h : MaxMunch L l (some r)) : r <:+ l :=
  match h.sound_some with | ⟨p, _, e⟩ => ⟨p, e.symm⟩

/-- All of `l`, if it is a word. -/
public
theorem whole (h : L l) : MaxMunch L l (some []) where
  sound | _, rfl => ⟨l, h, l.append_nil.symm⟩
  max _ _ _ _ := ⟨[], rfl, List.nil_suffix⟩

/-- A word `w` that no word continues past the character `c` after it. -/
public
theorem of_stop {w c} (hw : L w) (h : ∀ x, ¬L (w ++ c :: x)) : MaxMunch L (w ++ c :: r) (some (c :: r)) where
  sound | _, rfl => ⟨w, hw, rfl⟩
  max _ _ hp e := ⟨c :: r, rfl, match List.append_eq_append_iff.mp e with
    | .inl ⟨[], _, e⟩ => e ▸ List.suffix_refl _
    | .inl ⟨_ :: x, e, e'⟩ => nomatch h x ((List.cons.inj e').left ▸ e ▸ hp)
    | .inr ⟨x, _, e⟩ => e ▸ List.suffix_append x (c :: r)⟩

/-- A word that no word continues: it is the longest match, whatever follows. -/
public
theorem of_longest {w} (hw : L w) (h : ∀ c x, ¬L (w ++ c :: x)) : MaxMunch L (w ++ r) (some r) :=
  match r with
  | [] => w.append_nil.symm ▸ whole hw
  | c :: _ => of_stop hw (h c)

/-- Nothing matches the empty language. -/
public
theorem empty : MaxMunch (fun _ => False) l none := ⟨nofun, nofun⟩

/-- At the end of the input only the empty word can match. -/
public
theorem nil {b : Bool} (hb : L [] ↔ b) : MaxMunch L [] (bif b then some [] else none) where
  sound r hr := match b, hb, hr with | true, hb, rfl => ⟨[], hb.mpr rfl, rfl⟩
  max
    | [], _, hp, rfl => match b, hb with
      | true, _ => ⟨[], rfl, List.suffix_refl []⟩
      | false, hb => nomatch hb.mp hp
    | _ :: _, _, _, e => nomatch e

/-- Read `c`, then lex `L'`: a longest match of `L'` after `c` gives one of `L` from `c`. -/
public
theorem cons {c} {b : Bool} {o : Option (List γ)} (h : MaxMunch L' l o)
    (hc : ∀ w, L (c :: w) ↔ L' w) (hb : L [] ↔ b) :
    MaxMunch L (c :: l) (o.or (bif b then some (c :: l) else none)) where
  sound r hr := match o, h, hr with
    | some _, h, rfl =>
      let ⟨p, hp, e⟩ := h.sound_some
      ⟨c :: p, (hc p).mpr hp, congrArg (c :: ·) e⟩
    | none, _, hr => match b, hb, hr with | true, hb, rfl => ⟨[], hb.mpr rfl, rfl⟩
  max
    | [], _, hp, rfl => match o, h with
      | some r', h => ⟨r', rfl, h.suffix.trans (List.suffix_cons c l)⟩
      | none, _ => match b, hb with
        | true, _ => ⟨_, rfl, List.suffix_refl _⟩
        | false, hb => nomatch hb.mp hp
    | _ :: p, r, hp, e => match List.cons.inj e with
      | ⟨rfl, e⟩ => match o, h.max p r ((hc p).mp hp) e with | some _, ⟨_, rfl, hs⟩ => ⟨_, rfl, hs⟩

/-- Either language, by the longest of the two matches. -/
public
theorem or {o₁ o₂ o : Option (List γ)} (h₁ : MaxMunch L₁ l o₁) (h₂ : MaxMunch L₂ l o₂)
    (hs : ∀ r ∈ o, r ∈ o₁ ∨ r ∈ o₂) (hm₁ : ∀ r ∈ o₁, ∃ r' ∈ o, r' <:+ r) (hm₂ : ∀ r ∈ o₂, ∃ r' ∈ o, r' <:+ r) :
    MaxMunch (fun w => L₁ w ∨ L₂ w) l o where
  sound r hr := (hs r hr).elim
    (fun h => (h₁.sound r h).imp fun _ ⟨hp, e⟩ => ⟨.inl hp, e⟩)
    (fun h => (h₂.sound r h).imp fun _ ⟨hp, e⟩ => ⟨.inr hp, e⟩)
  max
    | p, r, .inl hp, e => let ⟨r₁, h, hs⟩ := h₁.max p r hp e; (hm₁ r₁ h).imp fun _ => .imp_right (·.trans hs)
    | p, r, .inr hp, e => let ⟨r₂, h, hs⟩ := h₂.max p r hp e; (hm₂ r₂ h).imp fun _ => .imp_right (·.trans hs)

/-- `L₁` matched first wins, if no word of `L₁` is empty and none starts like a word of `L₂`. -/
public
theorem orElse {σ} (m : σ → List γ) {o₁ o₂ : Option σ}
    (h₁ : MaxMunch L₁ l (o₁.map m)) (h₂ : MaxMunch L₂ l (o₂.map m)) (hn : ¬L₁ [])
    (hd : ∀ c w w', L₁ (c :: w) → L₂ (c :: w') → False) :
    MaxMunch (fun w => L₁ w ∨ L₂ w) l ((o₁ <|> o₂).map m) :=
  match o₁, h₁ with
  | none, h₁ => {
    sound r hr := (h₂.sound r hr).imp fun _ => .imp_left .inr
    max p r hp e := hp.elim (nomatch h₁.max_none · e) (h₂.max p r · e)
  }
  | some _, h₁ => {
    sound r hr := (h₁.sound r hr).imp fun _ => .imp_left .inl
    max
      | p, r, .inl hp, e => h₁.max p r hp e
      | p, _, .inr hp, e => match p, h₁.sound_some with
        | [], ⟨u, _, e'⟩ => ⟨_, rfl, u, e'.symm.trans e⟩
        | _ :: _, ⟨[], hu, _⟩ => nomatch hn hu
        | c :: p, ⟨_ :: u, hu, e'⟩ => nomatch hd c u p ((List.cons.inj (e'.symm.trans e)).left ▸ hu) hp
  }

section Seq
-- No character that continues a word of `L₁` starts a word of `L₂`.
variable (hd : ∀ w c x w', L₁ w → L₁ (w ++ c :: x) → L₂ (c :: w') → False)
include hd

/-- **The key step.** Lex `L₁` greedily from `l = u ++ v ++ r`, where `u` is in `L₁` and `v` is
in `L₂`. Under `hd`, the greedy match either stops exactly after `u`, or goes past it only when
`v` is empty. -/
theorem split {u v r} (h : MaxMunch L₁ l (some r₁)) (hu : L₁ u) (hv : L₂ v)
    (e : l = u ++ (v ++ r)) : r₁ = v ++ r ∨ (v = [] ∧ r₁ <:+ r) :=
  match h.sound_some, h.max_some hu e with
  | _, ⟨[], ht⟩ => .inl ht
  | ⟨u', hu', e'⟩, ⟨c :: t, ht⟩ => match v, ht, hv with
    | [], ht, _ => .inr ⟨rfl, c :: t, ht⟩
    | _ :: v, ht, hv =>
      have : u' = u ++ c :: t := List.append_cancel_right $
        calc u' ++ r₁
         _ = l := e'.symm
         _ = u ++ (_ :: v ++ r) := e
         _ = u ++ (c :: t ++ r₁) := congrArg (u ++ ·) ht.symm
         _ = u ++ c :: t ++ r₁ := (List.append_assoc ..).symm
      nomatch hd u c t v hu (this ▸ hu') ((List.cons.inj ht).left ▸ hv)

/-- Lexing `L₁` and then `L₂` keeps longest match. -/
public
theorem seq {σ τ} (m : σ → List γ) (m' : τ → List γ) {o : Option σ} {k : σ → Option τ}
    (h₁ : MaxMunch L₁ l (o.map m)) (h₂ : ∀ s, MaxMunch L₂ (m s) ((k s).map m')) :
    MaxMunch (Concat L₁ L₂) l ((o >>= k).map m') :=
  match o, h₁ with
  | none, h₁ => {
    sound := nofun
    max | _, _, ⟨_, _, hu, _, rfl⟩, e => nomatch h₁.max_none hu (e.trans (List.append_assoc ..))
  }
  | some s, h₁ => show MaxMunch _ l ((k s).map m') from match k s, h₂ s with
    | none, h₂ => {
      sound := nofun
      max | _, _, ⟨_, _, hu, hv, rfl⟩, e => match h₁.split hd hu hv (e.trans (List.append_assoc ..)) with
        | .inl e => nomatch h₂.max_none hv e
        | .inr ⟨e, _⟩ => nomatch h₂.max_none (e ▸ hv) rfl
    }
    | some _, h₂ => {
      sound
        | _, rfl =>
          let ⟨u, hu, e⟩ := h₁.sound_some
          let ⟨v, hv, e'⟩ := h₂.sound_some
          ⟨u ++ v, ⟨u, v, hu, hv, rfl⟩, e.trans $ (congrArg (u ++ ·) e').trans (List.append_assoc ..).symm⟩
      max
        | _, _, ⟨_, _, hu, hv, rfl⟩, e => ⟨_, rfl, match h₁.split hd hu hv (e.trans (List.append_assoc ..)) with
          | .inl e => h₂.max_some hv e
          | .inr ⟨e, hs⟩ => (h₂.max_some (e ▸ hv) rfl).trans hs⟩
    }

end Seq

/-! ### Repetition -/

/-- Where no word of `L` matches, `Star L` matches the empty word. -/
public
theorem star_none (h : MaxMunch L l none) : MaxMunch (Star L) l (some l) where
  sound | _, rfl => ⟨[], .nil, rfl⟩
  max
    | _, _, .nil, rfl => ⟨l, rfl, List.suffix_refl l⟩
    | _, _, .cons _ _ hu _, e => nomatch h.max_none hu (e.trans (List.append_assoc ..))

/-- A word of `L`, then the longest match of `Star L`, is the longest match of `Star L`, if no
character that continues a word of `L` starts a word of `Star L`. -/
public
theorem star {m} (hd : ∀ w c x w', L w → L (w ++ c :: x) → Star L (c :: w') → False)
    (h₁ : MaxMunch L l (some m)) (h₂ : MaxMunch (Star L) m (some r)) : MaxMunch (Star L) l (some r) where
  sound
    | _, rfl =>
      let ⟨u, hu, e⟩ := h₁.sound_some
      let ⟨v, hv, e'⟩ := h₂.sound_some
      ⟨u ++ v, .cons u v hu hv, e.trans $ (congrArg (u ++ ·) e').trans (List.append_assoc ..).symm⟩
  max
    | _, _, .nil, rfl => ⟨r, rfl, h₂.suffix.trans h₁.suffix⟩
    | _, _, .cons _ _ hu hv, e => ⟨r, rfl, match h₁.split hd hu hv (e.trans (List.append_assoc ..)) with
      | .inl e => h₂.max_some hv e
      | .inr ⟨_, hs⟩ => h₂.suffix.trans hs⟩

end MaxMunch
