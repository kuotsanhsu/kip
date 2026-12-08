/-! # Lists

Induction from the back, and `List.All`, for reading left-recursive grammar rules. -/

namespace List

variable {α}

recall String.push_induction
@[elab_as_elim, suggest_for List.append_singleton_induction]
theorem push_induction {motive : List α → Prop} (empty : motive [])
    (push : ∀ as a, motive as → motive (as ++ [a])) (as : List α) : motive as :=
  suffices motive as.reverse.reverse from as.reverse_reverse.subst this
  as.reverse.rec empty fun a as (h : motive as.reverse) =>
  suffices motive (as.reverse ++ [a]) from as.reverse_cons.symm.subst this
  push as.reverse a h

def All (p : α → Prop) (as : List α) : Prop := ∀ a ∈ as, p a

namespace All

variable {p : α → Prop} {a : α} {as bs : List α}

theorem nil : [].All p := nofun
theorem head : (a :: as).All p → p a
  | h => h a (.head as)
theorem tail : (a :: as).All p → as.All p
  | h, b, hb => h b (hb.tail a)
theorem singleton (h : p a) : [a].All p
  | _, .head [] => h
recall all_append
theorem append : as.All p → bs.All p → (as ++ bs).All p
  | has, hbs, c, hc => (mem_append.mp hc).elim (has c) (hbs c)
theorem append' (h : (as ++ bs).All p) : as.All p ∧ bs.All p where
  left a ha := h a (mem_append_left bs ha)
  right b hb := h b (mem_append_right as hb)

@[elab_as_elim]
theorem push_induction {motive : List α → Prop} (empty : motive [])
    (push : ∀ as a, motive as → p a → motive (as ++ [a])) : as.All p → motive as :=
  as.push_induction (fun _ => empty)
    fun as a ih h => h.append'.rec fun has ha => push as a (ih has) ha.head

end All

end List
