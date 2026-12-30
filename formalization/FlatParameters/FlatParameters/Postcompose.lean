import FlatParameters.Deformation
import FlatParameters.EquivInd
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def post (t a f : Script) :=
  lam (arr t a) fun k => lam t fun x => app f (app k x)
def postType (i : Nat) := piT (U i) fun t => piT (U i) fun a =>
  piT (U i) fun b => piT (equiv a b) fun e =>
    eqv (arr t a) (arr t b) (post t a (fst e))

def postBody (i : Nat) := lam (indEquivType i) fun inductionOn =>
  lam (deformType i) fun deformation =>
  lam (U i) fun t => lam (U i) fun a =>
  let c := lam (U i) fun b => lam (arr a b) fun f =>
    eqv (arr t a) (arr t b) (post t a f)
  let base := app (app (app deformation (arr t a)) (post t a (idF a))) (lam (arr t a) eta)
  app (app (app inductionOn a) c) base

def postInputs (i : Nat) := arr (indEquivType i) (arr (deformType i) (postType i))

theorem postBodyTyped :
    Every .empty (postBody 0).read (postInputs 0).read :=
  verified (t := postBody 0) (a := postInputs 0) 80 (by unfold derivable; decide +kernel)

def postProof := app (app (postBody 0) (indEquiv 0)) (deform 0)

theorem postTyped : Every .empty postProof.read (postType 0).read :=
  (postBodyTyped.app indEquivTyped).app deformTyped

end RSTT.FlatParameters.Derivation
