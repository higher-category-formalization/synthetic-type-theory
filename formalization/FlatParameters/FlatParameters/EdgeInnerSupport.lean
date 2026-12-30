import FlatParameters.DiagonalCut
import FlatParameters.MarkedPair
import FlatParameters.RelativeGlueCut

/-! An equation imposed only on a subface is already determined on the larger face. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open GluingHorn (factors predProp total rim cutAt restr orthogonal flatAt)
def contained (t q h : Form) := all t fun i => arr (app q i) (app h i)
def supportRule := factors all fun t h q d =>
  arr (predProp t h) (arr (contained t q h) (orthogonal t h (cutAt t q d)))
def supportBody := lam GluingHorn.qi fun inv => lam GluingHorn.fullExtType fun ext =>
  lam GluingHorn.faceExtType fun face => factors lam fun t h q d =>
  lam (predProp t h) fun m => lam (contained t q h) fun j =>
    let a := cutAt t q d
    let x := flatAt t a
    let y := rim t h a
    let r := restr t h a
    let b := total t h
    let k := lam y fun s => lam t fun i => lam (app q i) fun v =>
      two s (pair b i (two j i v)) v
    let l := lam x fun f => app (six ext t h q d (app k (app r f)) f)
      (lam t fun i => lam (app q i) fun v => refl (two f i v))
    let p := lam y fun s => app (six face t h q d (app k s) s)
      (lam t fun i => lam (app q i) fun v => lam (app h i) fun u =>
        ap (lam (app h i) fun w => two s (pair b i w) v) (three m i (two j i v) u))
    six inv x y r k l p
def supportArgs := arr GluingHorn.qi (arr GluingHorn.fullExtType (arr GluingHorn.faceExtType supportRule))

theorem supportChecked : Every .empty (supportBody 0) (supportArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def fullOp := Expr.two .app (GluingHorn.fullExtTerm 0) extProof.read
def supportOp := Expr.two .app (evaluate (supportBody 0) (qinvRule 0).read fullOp) GluingHorn.faceOp
theorem supportTyped (Γ : Env) : Judges Γ supportOp (supportRule 0) := by
  have a : Judges Γ (supportBody 0) (supportArgs 0) := supportChecked.closed 0 Γ
  have b : Judges Γ fullOp (GluingHorn.fullExtType 0) :=
    (GluingHorn.fullExtChecked.app GluingHorn.feTyped).closed 0 Γ
  have c : Judges Γ GluingHorn.faceOp (GluingHorn.faceExtType 0) := GluingHorn.faceOpChecked.closed 0 Γ
  exact ((a.app (qinv Γ 0)).app b).app c

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
