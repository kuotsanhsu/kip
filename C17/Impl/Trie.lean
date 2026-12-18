module

@[expose] public section

abbrev Option.cases.{v, u} {α : Type u} {motive : Option α → Sort v} (none : motive none)
  (some : ∀ a, motive (some a)) (t : Option α) : motive t := casesOn t none some

/-! # Tries

Finite sets of words, as in the "one of" rules of the grammar, stored to read a longest match one
character at a time.
-/

structure Trie where
  accept : Bool
  children : List (Char × Trie)

namespace Trie

def empty : Trie where
  accept := false
  children := []

instance : Inhabited Trie where default := empty

def next (c : Char) : Trie → Option Trie := List.lookup c ∘ children

def contains : List Char → Trie → Bool
  | [] => accept
  | c :: w => Option.cases false (contains w) ∘ next c

def upsert (c : Char) (f : Option Trie → Trie) : List (Char × Trie) → List (Char × Trie)
  | [] => [(c, f none)]
  | (d, t) :: cs => if d = c then (c, f t) :: cs else (d, t) :: upsert c f cs

abbrev accept.set (f : Bool → Bool) : Trie → Trie
  | t => {t with accept := f t.accept}

abbrev children.set (f : List (Char × Trie) → List ((Char × Trie))) : Trie → Trie
  | t => {t with children := f t.children}

def insert : List Char → Trie → Trie
  | [] => accept.set fun _ => true
  | c :: w => children.set $ upsert c fun o => (o.getD empty).insert w

def ofList : List (List Char) → Trie := List.foldr insert empty

theorem lookup_upsert {c d : Char} {f} : ∀ cs : List (Char × Trie),
    (upsert c f cs).lookup d = if d = c then some (f (cs.lookup c)) else cs.lookup d
  | [] => by grind [upsert, List.lookup]
  | (e, t) :: cs => have ih := @lookup_upsert c d f cs; by grind [upsert, List.lookup]

variable {d : Char} {w : List Char} {t : Trie}

@[simp]
theorem contains_empty : empty.contains w = false :=
  w.casesOn rfl fun _ _ => rfl

theorem contains_cons : t.contains (d :: w) = ((t.children.lookup d).getD empty).contains w :=
  suffices ∀ o : Option Trie, o.casesOn false (contains w) = (o.getD empty).contains w from this _
  Option.rec contains_empty.symm fun _ => rfl

theorem contains_insert (t : Trie) : ∀ u v, (t.insert u).contains v = (v == u || t.contains v)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | c :: u, d :: v => by
    have ih := ((t.children.lookup c).getD empty).contains_insert u v
    rw [insert, contains_cons, contains_cons, lookup_upsert]
    if h : d = c then simp [ih, h] else simp [h]

theorem contains_ofList : ∀ {ws}, (ofList ws).contains w ↔ w ∈ ws
  | [] => by simp [ofList]
  | v :: ws =>
    calc ((ofList ws).insert v).contains w = true
     _ = (w == v || (ofList ws).contains w = true) := by rw [contains_insert]; rfl
     _ ↔ w ∈ v :: ws := by simp [contains_ofList]

end Trie
