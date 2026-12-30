import FlatParameters.RhoOuterFixed

/-! The parameters for the comparison of the two pullbacks, including the first edge as label. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

namespace Parameters
open Transpose (add)
open Pullback.Standard (displayed)
def op := free 0
def a := free 1
def b := free 2
def l := free 3
def c := free 4
def f := free 5
def e := free 6
def d := free 7
def r := free 8
def k := free 9
def j := free 10
def y := free 11
def u := free 12
def v := free 13
def h := free 14
def compare := four (four (six op a b l c f e) d r k j) y u v h
def context (n : Nat) := ([
  Pullback.Standard.Use.commute a f v u 14, arr b y 13, arr a y 12, U n 11, isEquiv a b f 10,
  Pullback.Standard.Use.commute a f e d 9, arr c l 8, arr a l 7, arr b l 6, arr a b 5,
  U n 4, U n 3, U n 2, U n 1, (Fibers.fixed n).read] :
  List Expr).foldr (fun z t => Scope.bind t z) Scope.empty
def args (n : Nat) :=
  let first := add (add (add (fun _ => .univ 0) (Fibers.marked n)) (horns 5)) (displayedTotal 5)
  let tr := add (add (add first (Pullback.Standard.base 5)) (Family.triangles 5)) (decomp n 5)
  let values := add (add (add tr (forget 5)) (toBase 5)) (res 5)
  let laws := add (add (add values (over n)) (decomposeEquiv n)) (Family.arrows 5)
  add (add (add laws (label 5)) (forgetEdge 5)) (pathTerm n)
theorem assignment (Γ : Env) (n : Nat)
    (i : Judges (stage Γ n) (Fibers.marked n) (Fibers.fixed n).read)
    (a₁ : Judges (stage Γ n) (horns 5) (.univ n))
    (l₁ : Judges (stage Γ n) (Pullback.Standard.base 5) (.univ n))
    (p : Judges (stage Γ n) (displayed 5) ((Pullback.Standard.base 5).fn (.univ 0)))
    (f₁ : Judges (stage Γ n) (decomp n 5) (arr horns displayedTotal 5))
    (d₁ : Judges (stage Γ n) (toBase 5) (arr horns Pullback.Standard.base 5))
    (r₁ : Judges (stage Γ n) (res 5) (arr Family.triangles Pullback.Standard.base 5))
    (k₁ : Judges (stage Γ n) (over n) (commutes n I lo X A 5))
    (j₁ : Judges (stage Γ n) (decomposeEquiv n) (caseLaw n 5))
    (v₁ : Judges (stage Γ n) (forgetEdge 5) (arr displayedTotal Family.arrows 5))
    (h₁ : Judges (stage Γ n) (pathTerm n) (labelPath n 5)) :
    SubOK (context n).env (stage Γ n) (args n) := by
  have b₁ := Display.totalTyped l₁ p
  simp only [Nat.max_zero] at b₁
  unfold context args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact h₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact v₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact labelTyped Γ n a₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.arrowsTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact j₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact k₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact r₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact d₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Display.fstTyped l₁ p)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact f₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Triangular.inputTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact l₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact b₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact a₁)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact i)
  intro m t ρ w
  cases w.1

end Parameters

end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
