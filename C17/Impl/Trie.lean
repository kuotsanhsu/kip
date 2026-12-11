module

@[expose] public section

/-! # Tries

Finite sets of words, as in the "one of" rules of the grammar, stored to read a longest match one
character at a time. -/

/-- Whether the empty word is in, and for each next character, the trie of the rest. -/
inductive Trie where
  | node (accept : Bool) (children : List (Char × Trie))

namespace Trie

def empty : Trie := node false []

def accept : Trie → Bool | node a _ => a

/-- The trie of the words after `c`. -/
def next : Trie → Char → Option Trie | node _ cs, c => cs.lookup c

def contains (t : Trie) : List Char → Bool
  | [] => t.accept
  | c :: w => match t.next c with | some t => t.contains w | none => false

/-- Bind `c` to `f` of its binding. -/
def upsert (c : Char) (f : Option Trie → Trie) : List (Char × Trie) → List (Char × Trie)
  | [] => [(c, f none)]
  | (d, t) :: cs => if d = c then (c, f (some t)) :: cs else (d, t) :: upsert c f cs

def insert : Trie → List Char → Trie
  | node _ cs, [] => node true cs
  | node a cs, c :: w => node a (upsert c (fun o => (o.getD empty).insert w) cs)

def ofList (ws : List (List Char)) : Trie := ws.foldr (fun w t => t.insert w) empty

theorem lookup_upsert {c d : Char} {f} (cs : List (Char × Trie)) :
    (upsert c f cs).lookup d = if d = c then some (f (cs.lookup c)) else cs.lookup d := by
  induction cs with
  | nil => by_cases hd : d = c <;> simp [upsert, List.lookup, hd, beq_eq_false_iff_ne.mpr]
  | cons p cs ih =>
    obtain ⟨e, t⟩ := p
    by_cases he : e = c <;> by_cases hd : d = c <;> simp_all [upsert, List.lookup] <;>
      split <;> simp_all

theorem contains_empty : ∀ w, empty.contains w = false
  | [] | _ :: _ => rfl

theorem contains_insert (t : Trie) (w v : List Char) :
    (t.insert w).contains v = (v == w || t.contains v) := by
  induction w generalizing t v with
  | nil => obtain ⟨a, cs⟩ := t; cases v <;> simp [insert, contains, accept, next]
  | cons c w ih =>
    obtain ⟨a, cs⟩ := t
    cases v with
    | nil => simp [insert, contains, accept]
    | cons d v =>
      simp only [insert, contains, next, lookup_upsert]
      by_cases hd : d = c
      · subst hd; cases h : cs.lookup d <;> simp [ih, contains_empty]
      · simp [hd]

theorem contains_ofList (ws : List (List Char)) (v : List Char) :
    (ofList ws).contains v ↔ v ∈ ws := by
  induction ws with
  | nil => simp [ofList, contains_empty]
  | cons w ws ih => simp_all [ofList, contains_insert]

end Trie
