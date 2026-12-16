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

theorem lookup_upsert {c d : Char} {f} : ∀ cs : List (Char × Trie),
    (upsert c f cs).lookup d = if d = c then some (f (cs.lookup c)) else cs.lookup d
  | [] => by grind [upsert, List.lookup]
  | (e, t) :: cs =>
    have ih := lookup_upsert (c := c) (f := f) (d := d) cs; by grind [upsert, List.lookup]

theorem contains_empty : ∀ w, empty.contains w = false
  | [] | _ :: _ => rfl

theorem getD_contains : ∀ (o : Option Trie) (v : List Char),
    (o.getD empty).contains v = (match o with | some t => t.contains v | none => false)
  | some _, _ => rfl
  | none, v => contains_empty v

/-- After its first character, a word is in the child trie, or in the empty one. -/
theorem contains_cons (a : Bool) (cs : List (Char × Trie)) (d : Char) (v : List Char) :
    (node a cs).contains (d :: v) = ((cs.lookup d).getD empty).contains v :=
  (getD_contains (cs.lookup d) v).symm

theorem contains_insert : ∀ (t : Trie) (w v : List Char),
    (t.insert w).contains v = (v == w || t.contains v)
  | .node _ _, [], [] | .node _ _, [], _ :: _ | .node _ _, _ :: _, [] => rfl
  | .node a cs, c :: w, d :: v =>
    have ih := contains_insert ((cs.lookup c).getD empty) w v
    if h : d = c then by simp [insert, contains_cons, lookup_upsert, ih, h]
    else by simp [insert, contains_cons, lookup_upsert, h]

theorem contains_ofList : ∀ (ws : List (List Char)) (v : List Char),
    (ofList ws).contains v ↔ v ∈ ws
  | [], v => by simp [ofList, contains_empty]
  | w :: ws, v => (congrArg (· = true) (contains_insert (ofList ws) w v)).to_iff.trans
    (by simp [contains_ofList ws v])

end Trie
