module

public import C17.Impl.Lexeme
public import C17.Impl.TokenAutomaton
public import C17.Theory.PreprocessingToken
import C17.Impl.Automaton.Run
import C17.Impl.Automaton.Words
import C17.Impl.TokenAutomaton.Complete
import C17.Impl.TokenAutomaton.Sound

/-! # The language of the automaton of preprocessing tokens, and what follows from it -/

namespace Token

/-- **The automaton reads the preprocessing tokens of §6.4p1**, header names and single other
characters aside. -/
public
theorem lang_iff {w : List Char} : automaton.Lang (.to .start) w ↔ Word w := ⟨sound, complete⟩

/-- The longest `Word` at `s`, by the automaton. -/
public
theorem run {ρ : Type} [FiniteStream ρ Char] (s : ρ) (n : Nat) :
    FiniteStream.Run Word s n (automaton.runPlus .start s n) :=
  have : automaton.Lang (.to .start) = Word := funext fun _ => propext lang_iff
  this ▸ automaton.run_plus (q := .start) Bool.false_ne_true s n

end Token

namespace PreprocessingToken

/-- What the automaton reads to a state that accepts is a token. -/
public
theorem of_read {header w q} (h : Token.read .start w = .to q) (hq : Token.accept q) :
    PreprocessingToken header w :=
  iff_word.mpr $ .inr $ .inl $ Token.lang_iff.mp $ show Token.automaton.accepts (Token.read .start w) from h ▸ hq

/-- **Where a token ends**: before a character that the automaton's state after it does not take,
if no header name goes on there. -/
public
theorem stop {header : Bool} {w q c x} (h : Token.read .start w = .to q) (hq : Token.accept q)
    (hc : Token.step q c = .stop) (hh : header → ¬HeaderName (w ++ c :: x)) :
    ¬PreprocessingToken header (w ++ c :: x) := fun ht =>
  match iff_word.mp ht with
  | .inl ⟨hb, hn⟩ => hh hb hn
  | .inr $ .inl hw =>
    have : Token.read .start (w ++ c :: x) = .stop :=
      Token.read_trans h $ (congrArg (x.foldl _ ·) hc).trans (Token.automaton.foldl_stop x)
    nomatch (congrArg Token.automaton.accepts this).symm.trans (Token.lang_iff.mpr hw)
  | .inr $ .inr ⟨_, _, e⟩ => match w, h with
    | [], rfl => nomatch hq
    | _ :: _, _ => nomatch (List.append_eq_nil_iff.mp (List.cons.inj e).right).right

/-- No token starts with white space. -/
public
theorem not_whiteSpace {header a w} (h : PreprocessingToken header (a :: w)) (ha : WhiteSpace a) : False :=
  match iff_word.mp h with
  | .inl ⟨_, h⟩ => HeaderName.not_start (nomatch · ▸ ha) (nomatch · ▸ ha) h
  | .inr $ .inl h => match a, ha, Token.lang_iff.mpr h with
    | _, .space, h | _, .horizontalTab, h | _, .newLine, h | _, .verticalTab, h | _, .formFeed, h =>
      nomatch (congrArg Token.automaton.accepts (Token.automaton.foldl_stop w)).symm.trans h
  | .inr $ .inr ⟨_, h, e⟩ => h ((List.cons.inj e).left ▸ ha)

end PreprocessingToken
