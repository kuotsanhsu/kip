module

public import C17.Impl.Phase3.Collect
import all C17.Impl.Phase3
import all C17.Impl.Phase3.Source
import all C17.Impl.Phase3.Collect
import C17.Proof.Scanner

/-! # What phase 3 emits

`Phase3.events` is phase 3 as a list: pulled from the verified lexers a piece at a time. `Phase3.run`
is that list, given to `emit` in order, and then the counts, which are the same whatever `emit` does
(`Phase3.run_eq`). The equation holds in every monad, lawful or not, so in `IO` too, and for both
kinds of phase 3, so what `c17scan --dump` prints is a function of this list, with or without the
fast path (`Utf8.Source.phase3_eq`). The list loses nothing: its pieces, one after another, are the
characters of phase 2 (`Phase3.flatten_events`). The counts are the numbers of its pieces
(`Phase3.counts_count`).

That the lines given are right is in `C17.Proof.Lines`. Not proved, but checked on examples: which
undefined behavior is reported, and where header names are recognized, as `events` and `run` share
`Directive`. -/

namespace FiniteStream

variable {ρ : Type} [FiniteStream ρ Char]

public
theorem isWord_iff : ∀ {s : ρ} {n w}, n ≤ (toList s).length → (isWord s n w ↔ read s n = w)
  | _, 0, [], _ => iff_of_true rfl (read_eq _ _)
  | s, 0, _ :: _, _ => iff_of_false nofun (read_eq s 0 ▸ nofun)
  | s, n + 1, w, h =>
    match e : next? s with
    | none => nomatch trans h (Nat.le_of_eq $ congrArg List.length $ next?_eq_none.mp e)
    | some (c, t) =>
      have h := Nat.le_of_succ_le_succ $ trans h $ Nat.le_of_eq $ congrArg List.length $ toList_of_next? e
      have er : read s (n + 1) = c :: read t n := by rw [read_eq, read_eq, toList_of_next? e]; rfl
      match w with
      | [] => er ▸ iff_of_false nofun nofun
      | d :: w =>
        have ew : isWord s (n + 1) (d :: w) = (c == d && isWord t n w) := by rw [isWord, e]
        calc isWord s (n + 1) (d :: w) = true
         _ ↔ c == d ∧ isWord t n w := ew ▸ Bool.and_eq_true_iff
         _ ↔ c = d ∧ read t n = w := and_congr beq_iff_eq (isWord_iff h)
         _ ↔ read s (n + 1) = d :: w := er ▸ List.cons_eq_cons.symm

variable [ByteOffset ρ]

namespace Phase3

/-- **Specification**: the pieces that phase 3 reads from `p`, by the verified lexers. -/
public
def events (a : ByteArray) (d : Directive) (p : ρ) : List (Event ρ) :=
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  let d := d.afterSpace a p w.after w.offset
  let rest := Element.elim (element? (d matches .include) w.after) (fun _ => []) fun kind after n _hx =>
    { kind? := some kind, start := w.after, after, length := n } :: events a (d.after kind w.after n) after
  if w.offset = 0 then rest else { kind? := none, start := p, after := w.after, length := w.offset } :: rest
termination_by (toList p).length
decreasing_by exact step_shorter (.mk w) _hx

/-- `es` given to `emit` in order, then `r`. -/
public
def emitAll {m : Type → Type} [Monad m] {α : Type} (emit : Event ρ → m Unit) (es : List (Event ρ)) (r : α) : m α :=
  es.foldr (fun e k => emit e >>= fun _ => k) (pure r)

omit [FiniteStream ρ Char] [ByteOffset ρ] in
/-- `emitAll` is `forM`, where the monad laws hold. -/
public
theorem emitAll_eq_forM {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (emit : Event ρ → m Unit) (r : α) :
    ∀ es, emitAll emit es r = es.forM emit >>= fun _ => pure r
  | [] => (pure_bind PUnit.unit fun _ => pure r).symm
  | e :: es => (congrArg (emit e >>= fun _ => ·) (emitAll_eq_forM emit r es)).trans (bind_assoc ..).symm

omit [ByteOffset ρ] in
theorem emitAll_elim {m : Type → Type} [Monad m] {α : Type} {emit : Event ρ → m Unit} {header} {q : ρ}
    {x? : Option (Element header q)} {stop : x? = none → α} {found : ∀ kind after n, Element.Found x? kind after n → m α}
    {es : ∀ kind after n, Element.Found x? kind after n → List (Event ρ)}
    {r : ∀ kind after n, Element.Found x? kind after n → α}
    (h : ∀ kind after n hx, found kind after n hx = emitAll emit (es kind after n hx) (r kind after n hx)) :
    Element.elim x? (fun e => pure (stop e)) found =
      emitAll emit (Element.elim x? (fun _ => []) es) (Element.elim x? stop r) :=
  match x? with
  | none => rfl
  | some _ => h ..

/-- **What `run` does**: it gives `emit` the pieces of `events` in order, nothing else, and returns
the counts, whatever `emit` does. No monad law is used: `IO` has none to offer. -/
public
theorem run_eq {m : Type → Type} [Monad m] [I : Phase3 ρ] (a : ByteArray) (emit : Event ρ → m Unit)
    (d : Directive) (lc : LineCounter) (p : ρ) (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) :
    run a emit d lc p spaces tokens comments ubs =
      emitAll emit (events a d p) (count a d lc p spaces tokens comments ubs) := by
  rw [run.eq_def, events, count, run.eq_def]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  rw [I.space_eq _ w, I.space_eq _ w]
  dsimp only
  rw [I.element_eq, I.element_eq, I.element_eq, I.element_eq]
  split
  · exact emitAll_elim fun kind after k hx => congrArg (emit _ >>= ·) $ funext fun _ => by
      have := step_shorter (.mk w) hx
      split <;> exact run_eq ..
  · exact congrArg (emit _ >>= ·) $ funext fun _ => emitAll_elim fun kind after k hx =>
      congrArg (emit _ >>= ·) $ funext fun _ => by
        have := step_shorter (.mk w) hx
        split <;> exact run_eq ..
termination_by (toList p).length

omit [ByteOffset ρ] in
theorem elim_ext {α : Type} {header} {q : ρ} {x? : Option (Element header q)} {stop : x? = none → α}
    {f g : ∀ kind after n, Element.Found x? kind after n → α} (h : ∀ kind after n hx, f kind after n hx = g kind after n hx) :
    Element.elim x? stop f = Element.elim x? stop g :=
  congrArg (Element.elim x? stop) $ funext fun _ => funext fun _ => funext fun _ => funext (h _ _ _)

/-- `run` does not depend on how phase 3 reads. -/
public
theorem run_congr {m : Type → Type} [Monad m] (I J : Phase3 ρ) (a : ByteArray) (emit : Event ρ → m Unit)
    (d : Directive) (lc : LineCounter) (p : ρ) (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) :
    @run _ _ _ _ _ I a emit d lc p spaces tokens comments ubs = @run _ _ _ _ _ J a emit d lc p spaces tokens comments ubs := by
  rw [@run.eq_def _ _ _ _ _ I, @run.eq_def _ _ _ _ _ J]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  rw [I.space_eq _ w, J.space_eq _ w]
  dsimp only
  rw [I.element_eq, I.element_eq, J.element_eq, J.element_eq]
  split
  · exact elim_ext fun kind after k hx => congrArg (emit _ >>= ·) $ funext fun _ => by
      have := step_shorter (.mk w) hx
      split <;> exact run_congr I J ..
  · exact congrArg (emit _ >>= ·) $ funext fun _ => elim_ext fun kind after k hx =>
      congrArg (emit _ >>= ·) $ funext fun _ => by
        have := step_shorter (.mk w) hx
        split <;> exact run_congr I J ..
termination_by (toList p).length

/-- `st` counts `es` on from `spaces`, `tokens` and `comments`. -/
public
structure Counts (es : List (Event ρ)) (spaces tokens comments : Nat) (st : Stats) : Prop where
  spaces_eq : st.spaces = spaces + es.countP (·.kind?.isNone)
  tokens_eq : st.tokens = tokens + es.countP (·.kind?.any Element.Kind.isPPToken)
  comments_eq : st.comments = comments + es.countP (·.kind?.any (!Element.Kind.isPPToken ·))

section
variable {es : List (Event ρ)} {spaces tokens comments : Nat} {st : Stats} {start after : ρ} {length : Nat}

omit [FiniteStream ρ Char] [ByteOffset ρ]

theorem Counts.space : Counts es (spaces + 1) tokens comments st →
    Counts ({ kind? := none, start, after, length } :: es) spaces tokens comments st
  | ⟨hs, ht, hc⟩ => ⟨by simp [hs]; omega, by simp [ht], by simp [hc]⟩

theorem Counts.element {kind : Element.Kind} :
    Counts es spaces (if kind.isPPToken then tokens + 1 else tokens) (if kind.isPPToken then comments else comments + 1) st →
    Counts ({ kind? := some kind, start, after, length } :: es) spaces tokens comments st :=
  match h : kind.isPPToken with
  | true => fun ⟨hs, ht, hc⟩ => ⟨by simp [hs], by simp [ht, h]; omega, by simp [hc, h]⟩
  | false => fun ⟨hs, ht, hc⟩ => ⟨by simp [hs], by simp [ht, h], by simp [hc, h]; omega⟩

end

omit [ByteOffset ρ] in
theorem Counts.elim {header} {q : ρ} {x? : Option (Element header q)} {stop : x? = none → Stats} {found}
    {es : ∀ kind after n, Element.Found x? kind after n → List (Event ρ)} {spaces tokens comments}
    (hs : ∀ h, Counts ([] : List (Event ρ)) spaces tokens comments (stop h))
    (hf : ∀ kind after n hx, Counts (es kind after n hx) spaces tokens comments (found kind after n hx)) :
    Counts (Element.elim x? (fun _ => []) es) spaces tokens comments (Element.elim x? stop found) :=
  match x? with
  | none => hs rfl
  | some _ => hf ..

/-- **The counts are right**: `count` counts the pieces of `events`, each as what it is. -/
public
theorem counts_count [I : Phase3 ρ] (a : ByteArray) (d : Directive) (lc : LineCounter) (p : ρ)
    (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) :
    Counts (events a d p) spaces tokens comments (count a d lc p spaces tokens comments ubs) := by
  rw [events, count, run.eq_def]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  rw [I.space_eq _ w]
  dsimp only
  rw [I.element_eq, I.element_eq]
  split
  · exact .elim (fun _ => ⟨rfl, rfl, rfl⟩) fun kind after k hx => .element $ by
      have := step_shorter (.mk w) hx
      rw [pure_bind]
      match kind.undefined _ w.after k with
      | []
      | _ :: _ => exact counts_count ..
  · exact .space $ .elim (fun _ => ⟨rfl, rfl, rfl⟩) fun kind after k hx => .element $ by
      have := step_shorter (.mk w) hx
      rw [pure_bind]
      match kind.undefined _ w.after k with
      | []
      | _ :: _ => exact counts_count ..
termination_by (toList p).length

/-- **Phase 3 loses nothing**: its pieces, one after another, are the characters it reads. -/
public
theorem flatten_events (a : ByteArray) (d : Directive) (p : ρ) :
    (events a d p).flatMap (fun e => read e.start e.length) = toList p := by
  rw [events]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  have hw : read p w.offset ++ toList w.after = toList p := read_eq p _ ▸ w.text_append
  have rest (header : Bool) (d : Directive) : List.flatMap (fun e => read e.start e.length)
      (Element.elim (element? header w.after) (fun _ => []) fun kind after n _ =>
        ({ kind? := some kind, start := w.after, after, length := n } : Event ρ) :: events a (d.after kind w.after n) after) =
      toList w.after :=
    match hx : element? header w.after with
    | none => (element_eq_none_iff.mp hx).symm
    | some x => by
      have := step_shorter (.mk w) (hx ▸ Element.Found.mk x : Element.Found (element? header w.after) x.kind x.after x.length)
      rw [Element.elim, List.flatMap_cons, flatten_events, read_eq]
      exact x.text_append
  dsimp only
  split
  case isTrue h => exact (rest ..).trans $ by simpa [h, w, read_eq] using hw
  case isFalse => exact List.flatMap_cons.trans $ (congrArg (read p w.offset ++ ·) (rest ..)).trans hw
termination_by (toList p).length

end Phase3

end FiniteStream

namespace Utf8.Source

open FiniteStream

/-- The pieces of a file, by the verified lexers. -/
public
def events (s : Utf8.Source) : List (Phase3.Event (Phase2 s)) := Phase3.events s.bytes .start (Phase2.start s)

/-- **What phases 1 to 3 emit** is `events`, by the fast path as by the verified lexers, in every
monad: so `c17scan` prints the same with `--model`, and reports the same with `--dump`. -/
public
theorem phase3_eq {m : Type → Type} [Monad m] (s : Utf8.Source) (emit : Phase3.Event (Phase2 s) → m Unit) :
    ∀ model, s.phase3 model emit = Phase3.emitAll emit s.events (s.count false)
  | true => (Phase3.run_eq (I := Phase2.model) ..).trans $ congrArg (Phase3.emitAll emit _) $
    congrArg Id.run $ Phase3.run_congr ..
  | false => Phase3.run_eq ..

/-- The counts of a file are the numbers of its pieces. -/
public
theorem counts_count (s : Utf8.Source) (model : Bool) : Phase3.Counts s.events 0 0 0 (s.count model) :=
  match model with
  | true => show Phase3.Counts _ _ _ _ (@Phase3.count ..) from Phase3.counts_count (I := Phase2.model) ..
  | false => Phase3.counts_count ..

/-- What the tests collect is `events`. -/
public
theorem collect_eq (s : Utf8.Source) (model : Bool) : s.collect model = (s.count false, s.events.toArray) :=
  (congrFun (phase3_eq (m := StateM _) s _ model) _).trans $ (push ..).trans $ by simp
where
  push (r : Stats) : ∀ (es : List (Phase3.Event (Phase2 s))) (a : Array _),
      Phase3.emitAll (m := StateM _) (fun e => modify (·.push e)) es r a = (r, a ++ es.toArray)
    | [], _ => by simp; rfl
    | e :: es, a => (push r es (a.push e)).trans $ by simp

/-- The pieces of a file are its characters after phases 1 and 2. -/
public
theorem flatten_events (s : Utf8.Source) :
    s.events.flatMap (fun e => read e.start e.length) = splices (trigraphs (toList (Utf8.Cursor.start s))) :=
  Phase3.flatten_events ..

end Utf8.Source
