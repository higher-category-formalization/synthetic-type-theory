import FlatParameters.StartSelected
import FlatParameters.LocalPropositions
import FlatParameters.MarkedEdges
import FlatParameters.GluingInnerCut

namespace RSTT.FlatParameters.TransportStart
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def selected (a : Form) := Form.sum (TT.dsections a) fun f => TT.localEdge a f
def project (a : Form) := lam (selected a) fun z => app (fst z) lo
def equivalence (a : Form) := isEquiv (selected a) (app a lo) (project a)
def goal (a : Form) := arr (compared a) (arr (TT.hasLocal a) (equivalence a))

def onSections := Expr.two .app (evaluate (evaluate Factor.Start.proof
  (sections 1) (base 1)) (evaluateAtZero 1) (LocalSelection.triangles 1)) (restriction 1)
def onSectionsType := input Factor.Start.statement

theorem onSectionsTyped (Γ : Env) :
    Judges (Γ.bind edge) onSections onSectionsType := by
  have k := Factor.Start.proofTyped (Γ.bind edge)
  have v := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact (v.app (trianglesTyped Γ)).app (restrictionTyped Γ)

def sourceD := input fun s _ p t r => Factor.Start.object s (Selection.property s p t r)
def firstD := input fun s _ p t r => Factor.Start.first s p (Selection.property s p t r)
def rawChoice := (Selection.localAt (LocalSelection.code sections) (LocalSelection.code evaluateAtZero)
  (LocalSelection.code LocalSelection.triangles) (LocalSelection.code restriction) (LocalSelection.code (free 1)) 2).raw
theorem localSide : Conv rawChoice (TT.localEdge (free 0) (free 1) 2) :=
  .bind (.refl _) (.bind (.two .beta .beta) (LocalSelection.contractCongr
    (.bind (.refl _) (.two (.refl _) (.pack
      (convWk (convWk (convWk (convWk boundBeta.symm)))) (.refl _)
      (.pack (.bind (.refl _) (.two .beta .beta)) (.refl _) (.refl _)))))))
theorem sourceBeta : Conv sourceD (selected (free 0) 1) :=
  .bind (.refl _) (.trans .beta localSide)
theorem firstBeta : Conv firstD (project (free 0) 1) := .bind sourceBeta .beta
theorem projectionBeta : Conv onSectionsType (goal (free 0) 1) := by
  have e : Conv lifts (TT.hasLocal (free 0) 1) := ((conversion _ _ 70).get (by decide +kernel)).down
  exact .bind pathsBeta (convWk (.bind e (convWk
    (GluingHorn.mapCongr sourceBeta (.refl (base 1)) firstBeta))))

theorem goalTyped (Γ : Env) :
    Judges (Γ.bind edge) (goal (free 0) 1) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 140 (by decide +kernel)) (Extends.empty.bind _)

theorem transferTyped (Γ : Env) :
    Judges (Γ.bind edge) onSections (goal (free 0) 1) :=
  (onSectionsTyped Γ).conv (goalTyped Γ) projectionBeta

def conclusion := Realization.conditional fun a => arr (TT.hasLocal a) (equivalence a)
def comparison := Expr.two .app ((onSections.wk 0).wk 0)
  (Realization.compare Realization.inverseData)
def proof := Realization.lambda comparison

theorem proofTyped (Γ : Env) : Judges Γ proof conclusion := by
  have c := Realization.compareSegal (Realization.inverseDataTyped Γ)
  have f : Judges (Realization.withSegal Γ) ((onSections.wk 0).wk 0)
      ((compared (free 0) 3).fn (arr (TT.hasLocal (free 0)) (equivalence (free 0)) 3)) :=
    ((transferTyped Γ).wk Pointed.evidence).wk Realization.pointwise
  exact .lam (edgeTyped Γ) (.lam (Pointed.evidenceTyped Γ)
    (.lam (Realization.pointwiseTyped Γ) (f.applyFn c)))

end RSTT.FlatParameters.TransportStart
