import FlatParameters.RhoComputeSquare

/-! Split a pair conversion into three independent conversions before traversing the projected components. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Square
open Family (arrows)

namespace Fields
def reveal : Nat → (x : Expr) → Step x
| 0,x => ⟨x,.refl _⟩
| n+1,x =>
  match Compute.reduceOne (Compute.run 65) x with
  | none => ⟨x,.refl _⟩
  | some u =>
    let v := reveal n u.val
    ⟨_,.trans u.property v.property⟩
def packed : Expr → Bool
| .pack _ _ _ => true
| _ => false
def tag : Expr → Expr
| .pack t _ _ => t
| x => x
def left : Expr → Expr
| .pack _ x _ => x
| x => x
def right : Expr → Expr
| .pack _ _ x => x
| x => x
theorem split {x y : Expr} (h : packed x) (j : packed y) (a : Conv (tag x) (tag y))
    (b : Conv (left x) (left y)) (c : Conv (right x) (right y)) : Conv x y := by
  cases x <;> try contradiction
  cases y <;> try contradiction
  exact .pack a b c

def head (x : Expr) := (reveal 34 x).val
theorem combine {x y : Expr} (h : packed (head x)) (j : packed (head y))
    (a : Conv (tag (head x)) (tag (head y))) (b : Conv (left (head x)) (left (head y)))
    (c : Conv (right (head x)) (right (head y))) : Conv x y :=
  (reveal 34 x).property.trans ((split h j a b c).trans (reveal 34 y).property.symm)

end Fields
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
