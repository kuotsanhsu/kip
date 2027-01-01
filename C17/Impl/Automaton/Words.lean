module

public import C17.Impl.Automaton

/-! # Words of an automaton

What is proved of an automaton a step at a time holds of the words it reads. -/

namespace Automaton

variable {σ : Type} (m : Automaton σ)

/-- What is read on the way to a state where `P` holds: `P` of it with the digits that are still to
come, whichever they are. -/
@[expose]
public
def On (P : σ → List Char → Prop) : Step σ → List Char → Prop
  | .stop,     _ => True
  | .to q,     u => P q u
  | .past k q, u => ∀ v, (∀ y ∈ v, m.digit y) → v.length = (k - 1).toNat + 1 → P q (u ++ v)

public
theorem toNat_pred {k : UInt8} (hk : k ≠ 1) : (k - 1).toNat = (k - 1 - 1).toNat + 1 := by grind

/-- What each step keeps, one character keeps. -/
theorem On.next {P : σ → List Char → Prop} (h : ∀ {q u c}, P q u → m.On P (m.step q c) (u ++ [c])) {u c} :
    ∀ {r}, m.On P r u → m.On P (m.next r c) (u ++ [c])
  | .stop, _ => trivial
  | .to _, hu => h hu
  | .past k q, hu => by
    have hu (hc : m.digit c) v (hv : ∀ y ∈ v, m.digit y) (hl : v.length = (k - 1).toNat) : P q (u ++ [c] ++ v) :=
      u.append_cons c v ▸ hu (c :: v) (List.forall_mem_cons.mpr ⟨hc, hv⟩) (congrArg Nat.succ hl)
    rw [Automaton.next]
    split
    next hc =>
      split
      next hk => exact (u ++ [c]).append_nil ▸ hu hc [] nofun (by simp [hk])
      next hk => exact fun v hv hl => hu hc v hv (hl.trans (toNat_pred hk).symm)
    next => trivial

/-- What each step keeps, a word keeps. -/
public
theorem invariant {P : σ → List Char → Prop} (h : ∀ {q u c}, P q u → m.On P (m.step q c) (u ++ [c]))
    {q w} (hq : P q []) (hw : m.Lang (.to q) w) : ∃ r, m.accept r ∧ P r w :=
  have hw : m.accepts (w.foldl m.next (.to q)) := hw
  match w.foldl m.next (.to q), go (r := .to q) (u := []) hq, hw with | .to r, h, ha => ⟨r, ha, h⟩
where
  go : ∀ {w r u}, m.On P r u → m.On P (w.foldl m.next r) (u ++ w)
    | [], _, u, hu => u.append_nil.symm ▸ hu
    | c :: w, _, u, hu => u.append_cons c w ▸ go (On.next m h hu)

public
theorem foldl_stop : ∀ w : List Char, w.foldl m.next .stop = .stop
  | [] => rfl
  | _ :: w => foldl_stop w

/-- Digits are read as they must come. -/
public
theorem foldl_digits {q : σ} : ∀ {v : List Char} {k : UInt8},
    (∀ y ∈ v, m.digit y) → v.length = (k - 1).toNat + 1 → v.foldl m.next (.past k q) = .to q
  | c :: v, k, hv, hl =>
    have ⟨hc, hv⟩ := List.forall_mem_cons.mp hv
    have hl : v.length = (k - 1).toNat := Nat.succ.inj hl
    show v.foldl m.next (ite ..) = _ from ite_eq_left hc ▸
      if hk : k = 1 then
        have : v = [] := List.eq_nil_of_length_eq_zero (hl.trans (by simp [hk]))
        ite_eq_left hk ▸ this ▸ rfl
      else ite_eq_right hk ▸ foldl_digits hv (hl.trans (toNat_pred hk))

end Automaton
