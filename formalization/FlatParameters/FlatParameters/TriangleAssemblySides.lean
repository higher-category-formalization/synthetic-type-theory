import FlatParameters.TriangleAssemblyPoints
import FlatParameters.Triangle39Arrow
import FlatParameters.Triangle39Total

namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Product Glue productTyped glueTyped)
open Triangle39 (base square pull back baseTyped squareTyped pullTyped backTyped)
open GlueSquares (low high through output maps)
open Glue36.Applied (atAxisTyped alphaTyped choices choicesTyped)
open Categories (four coherent)
open GlueLift (Preserves)
open MarkedRows (pulled pulledTyped)
open TotalContraction (onTotal Detects)
open GluingHorn.LocalCut (localUnary)
variable {Γ : Env} {x a b c d f g h k l m n p r t u v w y e : Expr}
variable {i j o z : Expr}

open Triangle39 (a₂ a₂Typed w₀ w₁ w₀Typed w₁Typed lowRow highRow lowFour)

abbrev choicesOver := Triangle39.wSquare
def finalEdge (x a w : Expr) := Triangle39.g x a (w₁ x w)
def normal (x a w : Expr) := model x a (choicesOver x w) (w₀ x w) (a₂ x a) (finalEdge x a w)
def condition (x a w : Expr) :=
  agreement x a (choicesOver x w) (w₀ x w) (finalEdge x a w) (Triangle39.shift x a)
def conditionAt (x a w z i : Expr) :=
  requirement x a (choicesOver x w) (w₀ x w) (finalEdge x a w) (Triangle39.shift x a) z i
def witness (Γ : Env) (x a w d : Expr) :=
  origin Γ x a (choicesOver x w) (w₀ x w) (a₂ x a) (finalEdge x a w) d

theorem sub_res (s : Sub) (x f w : Expr) :
    sub s (Cocart.restrict 1 x f w) = Cocart.restrict 1 (sub s x) (sub s f) (sub s w) := by
  simp only [Cocart.restrict,sub_after,Transpose.sub_cubes,Transpose.sub_act]
theorem sub_over (s : Sub) (x w : Expr) :
    sub s (choicesOver x w) = choicesOver (sub s x) (sub s w) := by
  simp only [choicesOver,Triangle39.wSquare,sub_res,Triangle39.sub_square,Triangle39.sub_retract]
theorem sub_left (s : Sub) (x w : Expr) :
    sub s (w₀ x w) = w₀ (sub s x) (sub s w) := by
  simp only [w₀,sub_res,Triangle39.sub_bottomAxis,RelativeGluing.sub_Product]
theorem sub_final (s : Sub) (x a w : Expr) :
    sub s (finalEdge x a w) = finalEdge (sub s x) (sub s a) (sub s w) := by
  simp only [finalEdge,Triangle39.g,Glue36.Applied.alpha,Diagram38.sub_args,
    Triangle39.sub_rightRow,w₁,sub_res,Triangle39.sub_rightAxis,RelativeGluing.sub_Product]

variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (base x) a))
include hx ha hw
theorem choiceTyped :
    Judges Γ (choicesOver x w) (coherent (Triangle39.square x) (pull x a)) :=
  Triangle39.wSquareTyped hx ha hw
theorem normalTyped : Judges Γ (normal x a w) ((base x).fn (.univ 0)) :=
  (forms hx ha (choiceTyped hx ha hw) (w₀Typed hx ha hw) (a₂Typed hx ha)
    (Triangle39.gTyped hx ha (w₁Typed hx ha hw))).2.2

end RSTT.FlatParameters.Derivation.TriangleAssembly
