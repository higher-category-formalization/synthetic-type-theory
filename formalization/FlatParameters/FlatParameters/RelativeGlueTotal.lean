import FlatParameters.RelativeGlueTriangles

/-! A dependent orthogonality criterion for restriction of sections of a total space. -/

/-! The dependent-index version of LimitTotal. The family T varies
with the point of the indexing shape. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

namespace RelativeGluing
open Limits (rows pull relativeAt inverse counit unit)
open Script Sorting

def displaySumType (n : Nat) := displayShape n piT fun a b j t p =>
  arr (relativeAt a b j t) (arr (displayRelative a b j t p)
    (eqv (totalRows b t p) (totalRows a (Limits.along a j t) (Limits.along a j p)) (totalRes a b j t p)))

def sumBody (n : Nat) := lam (extendType n) fun ext => lam (chosenType n) fun ch =>
  lam (leftType n) fun l => lam (rightType n) fun r => lam (qinvType n) fun q =>
  displayShape n lam fun a b j t p =>
    lam (relativeAt a b j t) fun h => lam (displayRelative a b j t p) fun k =>
    let v := app (lift ext a b j t p) k
    let args := fun op => bin (lift op a b j t p) h (fst v)
    let f := totalRes a b j t p
    let g := back a j t p h (fst v)
    let law := app (args ch) (snd v)
    bin (bin (bin q (totalRows b t p) (totalRows a (Limits.along a j t) (Limits.along a j p))) f g) (app (args l) law) (args r)
def sumInputs (n : Nat) := arr (extendType n) (arr (chosenType n) (arr (leftType n)
   (arr (rightType n) (arr (qinvType n) (displaySumType n)))))
theorem sumBodyTyped : Every .empty (sumBody 0).read (sumInputs 0).read :=
  verified (t := sumBody 0) (a := sumInputs 0) 80 (by unfold derivable; decide +kernel)

def sum := bin (bin (sumBody 0) extend choose) left right
theorem sumTyped : Every .empty sum.read (arr (qinvType 0) (displaySumType 0)).read :=
  (((sumBodyTyped.app extendTyped).app chooseTyped).app leftTyped).app rightTyped

def displayTotal := Expr.two .app (shift 0 sum.read) (qinvRule 0).read
theorem displayTotalTyped (Γ : Env) : Judges Γ displayTotal (displaySumType 0).read := by
  have h : Judges Γ (shift 0 sum.read) ((qinvType 0).read.fn (displaySumType 0).read) := sumTyped.closed 0 Γ
  exact h.applyFn (qinv Γ 0)

end RelativeGluing
end RSTT.FlatParameters.Derivation
