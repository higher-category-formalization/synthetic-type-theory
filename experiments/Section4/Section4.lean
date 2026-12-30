import Foundation.RSTT.Extension
import Foundation.RSTT.Simplicial

/-!
# A dependent example with two independently bound points

X(t,s) inspects the comparison between t and s. The second point
is restricted to the endpoints. In the swapped type the two
variables are exchanged in the original family.
-/
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Ordinary.ProductExtension
namespace Section4

def B : Base theory 0 := ⟨CubeCtx.empty, []⟩
def w : WFContext B .nil := .nil .nil
def whole := Shape.full interval
def void := Shape.empty interval
def D := pushoutProduct boundary₁ whole void boundary₁

def paint {n : Nat} (x y : Point sig n) : Tm sig n 0 :=
  .glue (le x y) (le y x) .unit .unit

def paintTyped {n : Nat} {U : Base theory n} {x y : Point sig n}
    (d : WFContext U .nil) (hx : Typed U.cube x interval) (hy : Typed U.cube y interval) :
    HasType U .nil (paint x y) .unit :=
  let p : Holds U (.disj (le x y) (le y x)) := ⟨d.wf, leTotal hx hy⟩
  (Derivation.eta p (.unit d)).regular.out.2.2

def Y : Ty sig 2 0 :=
  .path .unit (paint (.var 1) (.var 0)) (paint (.var 1) (.var 0))

def a : Tm sig 1 0 := .refl (paint (.fst (.var 0)) (.snd (.var 0)))
def proj : PSub sig 2 1 := (ProductOrder.direct (U := interval) (V := interval)).projSub

def family : IsType ((B.over whole).over boundary₁) .nil Y :=
  let i := w.rebase (.enter w.wf whole)
  let v := i.rebase (.enter i.wf boundary₁)
  let t := paintTyped v (.var 1) (.var 0)
  .pathF (.unitF v) t t

def boundary : HasType (B.over D) .nil a (Y.ps proj) :=
  .introId (paintTyped (w.rebase (.enter w.wf D)) (.fst (.var 0)) (.snd (.var 0)))

def middle : Ty sig 0 0 := .ext D (whole.product boundary₁) (Y.ps proj) a
def left : Ty sig 0 0 := nested .direct boundary₁ whole void boundary₁ Y a
def right : Ty sig 0 0 :=
  nested .reverse void boundary₁ boundary₁ whole (Y.ps (.ofRen Ren.exchange)) a

def maps :
    JudgmentalIso B .nil middle left
      (.lam (curry .direct whole boundary₁ (.var 0)))
      (.lam (uncurry .direct whole boundary₁ (.var 0))) ×
    JudgmentalIso B .nil middle right
      (.lam (curry .reverse boundary₁ whole (.var 0)))
      (.lam (uncurry .reverse boundary₁ whole (.var 0))) :=
  ofTwoVariables (.toFull _) (.ofEmpty _) w family boundary

theorem distinct : Y ≠ Y.ps (.ofRen Ren.exchange) := by
  intro e
  cases e

end Section4
