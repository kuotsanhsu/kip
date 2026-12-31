module

public import C17.Impl.Scan.Phase2
import all C17.Impl.Scan
import all C17.Impl.Scan.Phase2

/-! # The scan loops do not depend on how phase 3 reads

`Phase3`'s laws say what its functions give, so any two instances make a scan loop the same function:
`c17scan` prints what `c17scan --model`, which runs the verified lexers alone, prints
(`scanPhase2_eq`). -/

namespace FiniteStream

variable {ρ : Type} [FiniteStream ρ Char] [ByteOffset ρ]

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
