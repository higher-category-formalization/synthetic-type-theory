import FlatParameters.DistributePairs
import FlatParameters.DistributeTypes

/-! The canonical dependent splitting map and its consequence for
equality of small types. -/
namespace RSTT.FlatParameters.Derivation.Distribute
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 25000
set_option maxHeartbeats 3700000

def splitType := params all fun i a d =>
  isEquiv (together i a d) (divided i a d) (divide i a d)
def splitBody := lam toIdentity fun l => lam fromIdentity fun r => lam GluingHorn.qi fun qi =>
  params lam fun i a d => six qi (together i a d) (divided i a d)
    (divide i a d) (join i a d) (three l i a d) (three r i a d)
def splitArgs := arr toIdentity (arr fromIdentity (arr GluingHorn.qi splitType))

def law := params all fun i a d => eq (together i a d) (divided i a d)
def lawBody := lam byEquiv fun ua => lam splitType fun s =>
  params lam fun i a d =>
    four ua (together i a d) (divided i a d) (divide i a d) (three s i a d)

theorem splitChecked : Every .empty (splitBody 0) (splitArgs 0) :=
  validate (by unfold accepts; decide +kernel)
theorem lawChecked : Every .empty (lawBody 0) (arr byEquiv (arr splitType law) 0) :=
  validate (by unfold accepts; decide +kernel)

def splitOp := Expr.two .app (evaluate (splitBody 0) left right) (qinvRule 0).read
def lawOp := evaluate (lawBody 0) (asType 0) splitOp

theorem splitTyped (Γ : Env) : Judges Γ splitOp (splitType 0) := by
  have t : Judges Γ (evaluate (splitBody 0) left right) (arr GluingHorn.qi splitType 0) :=
    ((splitChecked.app leftReady).app rightReady).closed 0 Γ
  exact t.app (qinv Γ 0)

theorem lawTyped (Γ : Env) : Judges Γ lawOp (law 0) := by
  have t : Judges Γ (.two .app (lawBody 0) (asType 0)) (arr splitType law 0) :=
    (lawChecked.app byEquivReady).closed 0 Γ
  exact t.app (splitTyped Γ)

end RSTT.FlatParameters.Derivation.Distribute
