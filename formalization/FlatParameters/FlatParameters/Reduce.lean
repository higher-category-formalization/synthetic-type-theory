import FlatParameters.Map

/-! Fuel-bounded conversion search. Each output carries a derivation.
No termination, confluence or completeness claim for untyped syntax. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev Step (x : Expr) := {y // Conv x y}

def head : (x : Expr) → Option (Step x)
| .two .app (.bind .lam _ _) _ => some ⟨_,.beta⟩
| .two .app (.one .mapFlat _) (.one .introFlat _) => some ⟨_,.mapFlat⟩
| .two .app (.two .app (.two .app (.two .app (.two (.ind _) _ x) _) _) y)
    (.one .refl z) =>
  if hy : y = x then if hz : z = x then some ⟨_,by subst y z; exact .ind⟩ else none else none
| .two .ap _ (.one .refl _) => some ⟨_,.apRefl⟩
| .two .split (.pack _ _ _) _ => some ⟨_,.split⟩
| .one .fst (.pack _ _ _) => some ⟨_,.fst⟩
| .one .snd (.pack _ _ _) => some ⟨_,.snd⟩
| .one .out (.one .introFlat _) => some ⟨_,.extract⟩
| .bind .letFlat (.one .introFlat _) _ => some ⟨_,.letFlat⟩
| _ => none

def descend (f : (x : Expr) → Step x) : (x : Expr) → Step x
| .two _ x y => ⟨_,.two (f x).2 (f y).2⟩
| .one _ x => ⟨_,.one (f x).2⟩
| .bind _ x y => ⟨_,.bind (f x).2 (f y).2⟩
| .pack s x y => ⟨_,.pack (f s).2 (f x).2 (f y).2⟩
| t => ⟨_,.refl t⟩

def reduce : Nat → (x : Expr) → Step x
| 0, x => ⟨_,.refl x⟩
| n+1, x =>
  let r := descend (reduce n) x
  match head r.val with
  | none => r
  | some s => ⟨_,r.property.trans (s.property.trans (reduce n s.val).property)⟩

def conversion (x y : Expr) (fuel : Nat := 60) : Option (PLift (Conv x y)) :=
  if e : x = y then some ⟨e ▸ Conv.refl _⟩ else
  let l := reduce fuel x
  let r := reduce fuel y
  if e : l.val = r.val then some ⟨l.property.trans (e.symm ▸ r.property.symm)⟩ else none

end RSTT.FlatParameters.Derivation
