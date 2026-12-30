import FlatParameters.ShortEdgesPatch
import FlatParameters.ShortEdgesOverlap
import FlatParameters.PromotionTriangleExt
import FlatParameters.PromotionRowEquality

/-! Cancel the inner restriction using its specified contractible
fibers. Function extensionality returns the result in the original
curried coordinates. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open Promotion.Interpolation (cancelType triangleExtType)

def through := lam GluingHorn.fe fun ext => lam cancelType fun inj =>
  twoTriangles lam fun d a t u =>
    lam (d.inner a) fun e => lam (d.equalityOnHorn t u) fun z =>
      let p := d.uncurry t
      let q := d.uncurry u
      let v := app (d.res a) p
      let w := app (d.res a) q
      let c := five ext d.horn (lam d.horn fun x => app (d.family a) (fst x)) v w z
      app (six inj (d.full a) (d.partialSection a) (d.res a) p q (app e w)) c

def throughType := twoTriangles all fun d a t u => arr (d.inner a)
  (arr (d.equalityOnHorn t u) (eq (d.uncurry t) (d.uncurry u)))
def throughArgs := arr GluingHorn.fe (arr cancelType throughType)
theorem throughChecked : Every .empty (through 0) (throughArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def throughOp := evaluate (through 0) extProof.read
  (app Promotion.Interpolation.cancel Promotion.Interpolation.allEqual 0)
theorem throughReady : Every .empty throughOp (throughType 0) :=
  (throughChecked.app GluingHorn.feTyped).app
    (Promotion.Interpolation.cancelChecked.app Promotion.Interpolation.centerChecked)

def toTriangle := lam triangleExtType fun ext =>
  twoTriangles lam fun d a t u =>
    lam (eq (d.uncurry t) (d.uncurry u)) fun p =>
      let v := lam d.i fun i => lam d.i fun j => lam (Horn.ord d.m j i) fun w =>
        ap (lam (d.full a) fun k => app k (Horn.atPoint d.i d.m i j w)) p
      six ext d.i d.m (d.plane a) t u v
def triangleType := twoTriangles all fun d _ t u =>
  arr (eq (d.uncurry t) (d.uncurry u)) (eq t u)
theorem toTriangleChecked : Every .empty (toTriangle 0) (arr triangleExtType triangleType 0) :=
  validate (by unfold accepts; decide +kernel)
def triangleOp := Expr.two .app (toTriangle 0) Promotion.Interpolation.extOp
theorem triangleReady : Every .empty triangleOp (triangleType 0) :=
  toTriangleChecked.app Promotion.Interpolation.extReady

def recover := lam onHornType fun gl => lam throughType fun h => lam triangleType fun k =>
  twoTriangles lam fun d a t u =>
    lam (d.inner a) fun e => lam (d.boundaryOf a t u) fun z =>
      let run := fun x => three (applyFrame x d) a t u
      app (run k) (two (run h) e (app (run gl) z))
def recoverType := twoTriangles all fun d a t u =>
  arr (d.inner a) (arr (d.boundaryOf a t u) (eq t u))
def recoverInputs := arr onHornType (arr throughType (arr triangleType recoverType))
theorem recoverChecked : Every .empty (recover 0) (recoverInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def recoverOp := Expr.two .app (evaluate (recover 0) patchOp throughOp) triangleOp
theorem recoverTyped (Γ : Env) : Judges Γ recoverOp (recoverType 0) := by
  have k : Judges Γ (recover 0) (recoverInputs 0) := recoverChecked.closed 0 Γ
  have m : Judges Γ throughOp (throughType 0) := throughReady.closed 0 Γ
  have n : Judges Γ triangleOp (triangleType 0) := triangleReady.closed 0 Γ
  exact ((k.app (patchTyped Γ)).app m).app n

end RSTT.FlatParameters.Derivation.ShortEdges
