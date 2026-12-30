import FlatParameters.GluingCutUse

/-! Run the extension using the actual choice, extensionality and
quasi-inverse terms. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

def faceOp := evaluate (faceExtTerm 0)
    (evaluate (pairwiseTerm 0) extProof.read pairElim.read) (.two .app (atPairsTerm 0) extProof.read)

theorem faceOpChecked : Every .empty faceOp (faceExtType 0) :=
  (faceExtChecked.app ((pairwiseChecked.app feTyped).app pairChecked)).app (atPairsChecked.app feTyped)

def closeOp := Expr.two .app (evaluate (closeTerm 0) (alignTerm 0) (.two .app (fullExtTerm 0) extProof.read))
    (.two .app (centerTerm 0) extProof.read)

theorem closeOpChecked : Every .empty closeOp (closeType 0) :=
  by
    have b := fullExtChecked.app feTyped
    have c := centerChecked.app feTyped
    have t := ((closeChecked.app alignChecked).app b).app c
    exact t

def beforeQI := evaluate (evaluate (finish 0) (realize 0) (useTriangles 0))
  (.two .app (left 0) closeOp) (.two .app (rightTriangle 0) faceOp)

theorem beforeChecked : Every .empty beforeQI (arr qi (arr conclusion coveredTest) 0) :=
  by
    have i := leftChecked.app closeOpChecked
    have j := rightTriangleChecked.app faceOpChecked
    have w := (((finishChecked.app realChecked).app trianglesChecked).app i).app j
    exact w

def onCover := evaluate beforeQI (qinvRule 0).read cutChoice

theorem onCoverTyped (Γ : Env) : Judges Γ onCover (coveredTest 0) := by
  have s : Judges Γ beforeQI (arr qi (arr conclusion coveredTest) 0) := beforeChecked.closed 0 Γ
  have t : Judges Γ (qinvRule 0).read (qi 0) := qinv Γ 0
  exact (s.app t).app (cutChoiceTyped Γ)

def cutRule := factors all fun t h q d => all (arr t (U 0)) fun w =>
  arr (predProp t h) (arr (predProp t q)
    (arr (covered t h q w) (arr (localTest t w d)
      (arr (orthogonal t h d) (orthogonal t h (cutAt t q d))))))

def discharge := lam apexType fun b => lam coveredTest fun u =>
  factors lam fun t h q d => lam (arr t (U 0)) fun w =>
    lam (predProp t h) fun l => lam (predProp t q) fun r =>
      two (six u t h q d w l) r (three b t q r)

theorem dischargeChecked : Every .empty (discharge 0) (arr apexType (arr coveredTest cutRule) 0) :=
  validate (by unfold accepts; decide +kernel)

def cutOp := evaluate (discharge 0) (.two .app (apexTerm 0) extProof.read) onCover
theorem cutTyped (Γ : Env) : Judges Γ cutOp (cutRule 0) := by
  have t : Judges Γ (.two .app (discharge 0) (.two .app (apexTerm 0) extProof.read))
      (arr coveredTest cutRule 0) :=
    (dischargeChecked.app (apexChecked.app feTyped)).closed 0 Γ
  exact t.app (onCoverTyped Γ)

end RSTT.FlatParameters.Derivation.GluingHorn
