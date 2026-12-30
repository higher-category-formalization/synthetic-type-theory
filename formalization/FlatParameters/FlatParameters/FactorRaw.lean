import FlatParameters.FactorProjection
import FlatParameters.LocalPropositions
import FlatParameters.MarkedEdges
import FlatParameters.GluingInnerCut

namespace RSTT.FlatParameters.TransportFactor
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def flagged (a : Form) := Form.sum (TT.dtriangle a) fun t => TT.localEdge a (TT.side t)
def projection (a : Form) := lam (flagged a) fun z => TT.diag (fst z)
def equivalence (a : Form) := isEquiv (flagged a) (TT.dsections a) (projection a)
def goal (a : Form) := arr (compared a) (arr (TT.hasLocal a) (equivalence a))

def onSections := Expr.two .app (evaluate (evaluate Factor.proof
  (sections 1) (base 1)) (evaluateAtZero 1) (LocalSelection.triangles 1)) (restriction 1)
def onSectionsType := input Factor.statement

theorem onSectionsTyped (Γ : Env) :
    Judges (Γ.bind edge) onSections onSectionsType := by
  have k := Factor.proofTyped (Γ.bind edge)
  have v := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact (v.app (trianglesTyped Γ)).app (restrictionTyped Γ)

def sourceD := input fun s _ p t r => Factor.source s p t r
def longD := input fun s _ p t r => Factor.long s p t r
def rawChoice := (Selection.localAt (LocalSelection.code sections) (LocalSelection.code evaluateAtZero)
  (LocalSelection.code LocalSelection.triangles) (LocalSelection.code restriction) (LocalSelection.code (TT.side (free 1))) 2).raw
theorem localSide : Conv rawChoice (TT.localEdge (free 0) (TT.side (free 1)) 2) :=
  .bind (.refl _) (.bind (.two .beta .beta) (LocalSelection.contractCongr
    (.bind (.refl _) (.two (.refl _) (.pack
      (convWk (convWk (convWk (convWk boundBeta.symm)))) (.refl _)
      (.pack (.bind (.refl _) (.two .beta .beta)) (.refl _) (.refl _)))))))
theorem sourceBeta : Conv sourceD (flagged (free 0) 1) := by
  apply Conv.bind (.refl _)
  exact .trans .beta (.trans (.two (.refl _) (.trans (.one .beta) .fst))
    (.trans .beta localSide))
theorem longBeta : Conv longD (projection (free 0) 1) := by
  apply Conv.bind sourceBeta
  exact .trans .beta (.trans (.one (.one (.trans (.one .beta) .fst)))
    (.trans (.one (.one .beta)) (.trans (.one .snd) .fst)))
theorem projectionBeta : Conv onSectionsType (goal (free 0) 1) := by
  have e : Conv lifts (TT.hasLocal (free 0) 1) := ((conversion _ _ 70).get (by decide +kernel)).down
  exact .bind pathsBeta (convWk (.bind e (convWk
    (GluingHorn.mapCongr sourceBeta (.refl (sections 1)) longBeta))))

theorem goalTyped (Γ : Env) :
    Judges (Γ.bind edge) (goal (free 0) 1) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 140 (by decide +kernel)) (Extends.empty.bind _)

theorem transferTyped (Γ : Env) :
    Judges (Γ.bind edge) onSections (goal (free 0) 1) :=
  (onSectionsTyped Γ).conv (goalTyped Γ) projectionBeta

end RSTT.FlatParameters.TransportFactor
