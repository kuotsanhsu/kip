module

public import C17.Impl.Scan.Phase2
import all C17.Impl.Scan
import all C17.Impl.Scan.Phase2

/-! # The scan loops do not depend on how phase 3 reads

`Phase3`'s laws say what its functions give, so any two instances make a scan loop the same function:
`c17scan` prints what `c17scan --model`, which runs the verified lexers alone, prints
(`scanPhase2_eq`). -/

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

public
theorem scanPure_eq (I J : Phase3 ρ) (a : ByteArray) (d : Directive) (lc : LineCounter) (p : ρ)
    (spaces tokens comments : Nat) (ubs : Array (Nat × Nat × Behavior)) :
    @scanPure _ _ _ I a d lc p spaces tokens comments ubs = @scanPure _ _ _ J a d lc p spaces tokens comments ubs := by
  rw [@scanPure.eq_def _ _ _ I, @scanPure.eq_def _ _ _ J]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  rw [I.space_eq _ w, J.space_eq _ w]
  dsimp only
  rw [I.element_eq, J.element_eq]
  congr 1
  funext kind after m hx
  split <;> exact scanPure_eq I J ..
termination_by (toList p).length
decreasing_by all_goals exact step_shorter (.mk w) hx

public
theorem scanDump_eq (I J : Phase3 ρ) (a : ByteArray) (d : Directive) (lc : LineCounter) (p : ρ) (st : Stats) :
    @scanDump _ _ _ I a d lc p st = @scanDump _ _ _ J a d lc p st := by
  rw [@scanDump.eq_def _ _ _ I, @scanDump.eq_def _ _ _ J]
  let w : Lexeme WhiteSpaces p := Lexer.whiteSpaces.lexemeOfEmpty nofun p
  rw [I.space_eq _ w, J.space_eq _ w]
  dsimp only
  rw [I.element_eq, J.element_eq]
  congr 1
  funext kind after m hx
  congr 1
  funext _
  exact scanDump_eq I J ..
termination_by (toList p).length
decreasing_by exact step_shorter (.mk w) hx

/-- **The fast path changes nothing that `c17scan` prints.** -/
public
theorem scanPhase2_eq (s : Utf8.Source) (dump : Bool) (st : Stats) :
    scanPhase2 s dump true st = scanPhase2 s dump false st :=
  match dump with
  | true => scanDump_eq ..
  | false => congrArg pure $ scanPure_eq ..

end FiniteStream
