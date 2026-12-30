import FlatParameters.ConstantDomain
import FlatParameters.MarkedEdges

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def S := I.fn (.var 3)
def T := (Constant.flatTriangle iS mS (Script.free 0) 4).raw
def R := (Constant.restriction iS mS (Script.free 0) bS lS dS kS 4).raw
def B := (Selection.boundary (Script.arr iS (Script.free 0))
  (Constant.evalSource iS (Script.free 0) bS) 4).raw

theorem sectionsBeta : Conv S (TT.dsections family 4) := .bind (.refl _) (.symm .beta)
theorem triangleBeta : Conv T (TT.dtriangle family 4) :=
  .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.symm .beta)))
theorem boundaryBeta : Conv B (TT.boundary family 4) :=
  .bind sectionsBeta (.bind (convWk sectionsBeta) (.two .beta .beta))
theorem restrictionBeta : Conv R (TT.toBoundary family 4) :=
  .bind triangleBeta (.pack (convWk boundaryBeta) (.refl _)
    (.pack (.bind (convWk sectionsBeta) (.two .beta .beta)) (.refl _) (.refl _)))

theorem targetBeta : Conv start target :=
  .bind sectionsBeta (.bind (.two .beta .beta) (LocalSelection.contractCongr
    (.bind (convWk (convWk triangleBeta)) (.two
      (.two (convWk (convWk (convWk restrictionBeta))) (.refl _))
      (.pack (convWk (convWk (convWk boundaryBeta))) (.refl _)
        (.pack (.bind (convWk (convWk (convWk sectionsBeta))) (.two .beta .beta))
          (.refl _) (.refl _)))))))

theorem longBeta : Conv expanded long := by
  exact targetBeta.subst (fun
    | 0 => .bind .lam I (.two .app (.var 1) (.var 0))
    | n+1 => .var (n+1))

end RSTT.FlatParameters.Stationary
