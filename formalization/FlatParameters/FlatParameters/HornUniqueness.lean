import FlatParameters.Contractions
import FlatParameters.Funext

/-! Propositionality of the dependent restriction test for any map
of small shapes. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Sorting
open Script

def restriction (t w k d : Script) :=
  lam (piT t (app d)) fun f => lam w fun z => app f (app k z)
def fibers (_t w k d : Script) := piT w fun z => app d (app k z)
def innerOn (t w k d : Script) :=
  eqv (piT t (app d)) (fibers t w k d) (restriction t w k d)

def restrictionPropType (i : Nat) := piT (U i) fun t => piT (U i) fun w =>
  piT (arr w t) fun k => piT (arr t (U i)) fun d => isProp (innerOn t w k d)

def restrictionProp (i : Nat) := lam (contractPropType i) fun uniq =>
  lam (extType i) fun ext =>
  lam (U i) fun t => lam (U i) fun w => lam (arr w t) fun k => lam (arr t (U i)) fun d =>
    let r := innerOn t w k d
    let b := fibers t w k d
    let f := fiberT (piT t (app d)) (restriction t w k d)
    lam r fun u => lam r fun v =>
      let q := app (app ext b) (lam b fun z => contr (f z))
      app (app (app q u) v) (lam b fun z => app (app (app uniq (f z)) (app u z)) (app v z))

def restrictionPropInputs (i : Nat) := arr (contractPropType i) (arr (extType i) (restrictionPropType i))
theorem restrictionPropTyped :
    Every .empty (restrictionProp 0).read (restrictionPropInputs 0).read :=
  verified (t := restrictionProp 0) (a := restrictionPropInputs 0) 80 (by unfold derivable; decide +kernel)

def uniqueRestriction := app (app (restrictionProp 0) contractProof) extProof
theorem uniqueRestrictionTyped : Every .empty uniqueRestriction.read (restrictionPropType 0).read :=
  (restrictionPropTyped.app contractTyped).app funext
end Sorting
end RSTT.FlatParameters.Derivation
