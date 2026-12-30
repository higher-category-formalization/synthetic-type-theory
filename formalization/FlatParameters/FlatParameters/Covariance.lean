import FlatParameters.Contractions
import FlatParameters.TestMixed
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script
def liftType (j z p x : Script) :=
  sig (piT j (app p)) fun s => path (app s z) x

def cov (j z p : Script) :=
  piT (app p z) fun x => contr (liftType j z p x)

def covPropType (i : Nat) := piT (U i) fun j => piT j fun z =>
  piT (arr j (U i)) fun p => isProp (cov j z p)

def covProp (i : Nat) := lam (contractPropType i) fun uniq =>
  lam (extType i) fun ext =>
  lam (U i) fun j => lam j fun z => lam (arr j (U i)) fun p =>
  let c := cov j z p
  let target := lam (app p z) fun x => contr (liftType j z p x)
  lam c fun u => lam c fun v =>
    let paths := lam (app p z) fun x =>
      app (app (app uniq (liftType j z p x)) (app u x)) (app v x)
    app (app (app (app (app ext (app p z)) target) u) v) paths

def covInputs (i : Nat) := arr (contractPropType i) (arr (extType i) (covPropType i))

theorem covPropTyped :
    Every .empty (covProp 0).read (covInputs 0).read :=
  verified (t := covProp 0) (a := covInputs 0) 80 (by unfold derivable; decide +kernel)

def covProof := app (app (covProp 0) contractProof) extProof
theorem covTyped : Every .empty covProof.read (covPropType 0).read :=
  (covPropTyped.app contractTyped).app funext

end RSTT.FlatParameters.Derivation
