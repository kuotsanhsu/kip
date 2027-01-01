module

public import C17.Spec.Behavior
public import C17.Impl.Scanner

/-! # Undefined behavior of a lexeme

What a lexeme of phase 3 shows by itself. -/

namespace FiniteStream.Element

variable {ρ : Type} [FiniteStream ρ Char] {header : Bool} {origin : ρ}

/-- Whether a header name has a character or comment start that makes it undefined: **UB 6.4.7p3**
`Behavior.headerNameCharacters`. -/
@[expose]
public
def headerNameUndefined (w : List Char) : Bool :=
  match w.head?, w.drop 1 |>.dropLast with
  | some '<', s => s.contains '\'' || s.contains '\\' || s.contains '"' || comment s
  | some '"', s => s.contains '\'' || s.contains '\\' || comment s
  | _, _ => false
where comment : List Char → Bool
  | a :: b :: rest => (a == '/' && (b == '/' || b == '*')) || comment (b :: rest)
  | _ => false

/-- Whether `w` is a header name that `headerNameUndefined` makes undefined. Kept a call: header
names are rare, and the scan loops that ask, one copy for each stream type, stay small without a
copy of the header-name lexer in each. -/
@[noinline]
def headerNameCharacters (w : List Char) : Bool :=
  Lexer.headerName.accepts w && headerNameUndefined w

/-- The undefined behavior a lexeme of `kind` and `n` characters shows by itself. Not
`Behavior.nonBasicCharacter`, which depends on phase 7, nor `Behavior.ucnInIdentifier`, which needs
Annex D. -/
@[inline]
public
def Kind.undefined (kind : Kind) (header : Bool) (origin : ρ) (n : Nat) : List Behavior :=
  match kind with
  | partialComment => [.partialComment]
  | looseLiteral => [.quoteOther]
  | ppToken => if header && headerNameCharacters (FiniteStream.read origin n) then [.headerNameCharacters] else []
  | _ => []

@[inline]
public
def undefined (x : Element header origin) : List Behavior := x.kind.undefined header origin x.length

end FiniteStream.Element
