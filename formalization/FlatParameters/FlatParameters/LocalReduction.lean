import FlatParameters.LocalBoundary

/-! Pointed path criterion and the resulting implication for the type
of choices. The reverse implication starts with uniqueness for every
specified input, not merely uniqueness of the total choice function. -/
namespace RSTT.FlatParameters.LocalSelection
open TT Derivation
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def edgeProp := input fun s _ p t r => Script.piT s fun f =>
    Derivation.isProp (Selection.localAt s p t r f)
def atInputs := input Selection.uniqueAt
def paths := input Selection.compare
def lifts := input Selection.lifts

theorem edgePropTyped (Γ : Env) :
    Judges Γ (raw Selection.localProof) (.bind .pi edge edgeProp) := by
  have k := Selection.localProofTyped.closed 0 (Γ.bind edge)
  have q := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact .lam (edgeTyped Γ) ((q.app (trianglesTyped Γ)).app (restrictionTyped Γ))

theorem necessary (Γ : Env) :
    Judges Γ (raw Selection.necessary) (.bind .pi edge (atInputs.fn paths)) := by
  have k := Selection.necessaryTyped.closed 0 (Γ.bind edge)
  have q := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact .lam (edgeTyped Γ) ((q.app (trianglesTyped Γ)).app (restrictionTyped Γ))

theorem sufficient (Γ : Env) :
    Judges Γ (raw Selection.sufficient) (.bind .pi edge (paths.fn atInputs)) := by
  have k := Selection.sufficientTyped.closed 0 (Γ.bind edge)
  have q := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact .lam (edgeTyped Γ) ((q.app (trianglesTyped Γ)).app (restrictionTyped Γ))

theorem conclude (Γ : Env) :
    Judges Γ (raw Selection.liftProof) (.bind .pi edge (paths.fn (Test.prop lifts))) := by
  have k := Selection.liftProofTyped.closed 0 (Γ.bind edge)
  have q := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact .lam (edgeTyped Γ) ((q.app (trianglesTyped Γ)).app (restrictionTyped Γ))

end RSTT.FlatParameters.LocalSelection
