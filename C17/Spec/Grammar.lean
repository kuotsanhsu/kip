module

public
instance {α} : Coe (Prod α α) (List α) where
  coe | {fst, snd} => [fst, snd]

/-- §6.1p1  An optional symbol, indicated by the subscript "opt", as in *integer-suffixₒₚₜ*. -/
@[expose]
public
def Opt.{u} {α : Type u} (p : α → Prop) : Type u := Option (Subtype p)
public
instance (p : Char → Prop) : CoeOut (Opt p) (List Char) where
  coe | none => [] | some {val, ..} => [val]
public
instance (p : List Char → Prop) : CoeOut (Opt p) (List Char) where
  coe | none => [] | some {val, ..} => val

/-- The one-character words of a character class. -/
public
abbrev Single {γ} (p : γ → Prop) (w : List γ) : Prop := ∃ c, p c ∧ w = [c]

/-- Kleene plus. -/
public
inductive Plus {γ} (L : List γ → Prop) : List γ → Prop
  | single w : L w → Plus L w
  | tail s w : Plus L s → L w → Plus L (s ++ w)

/-- Kleene star. -/
public
inductive Star {γ} (L : List γ → Prop) : List γ → Prop
  | nil : Star L []
  | cons u v : L u → Star L v → Star L (u ++ v)
