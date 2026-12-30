import FlatParameters.CoherentCriterion
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting


def constantAt (t a : Script) := lam a fun y => lam t fun _ => y
def localAtType (t a : Script) := eqv a (arr t a) (constantAt t a)
def proofUnique (t a ext uniq : Script) :=
  let m := localAtType t a
  let b := arr t a
  let f := fiberT a (constantAt t a)
  lam m fun u => lam m fun v =>
    let q := bin ext b (lam b fun z => contr (f z))
    app (bin q u v) (lam b fun z => bin (app uniq (f z)) (app u z) (app v z))

def fixedType (n : Nat) := piT (U n) fun t => piT (U n) fun a => isProp (localAtType t a)
def fixedBody (n : Nat) := lam (extType n) fun ext => lam (contractPropType n) fun uniq =>
  lam (U n) fun t => lam (U n) fun a => proofUnique t a ext uniq
def fixedInputs (n : Nat) := arr (extType n) (arr (contractPropType n) (fixedType n))

def varyingType (n : Nat) := piT (U n) fun i => piT (arr i (arr i (U n))) fun p =>
  piT (U n) fun a => isProp (piT i fun u => piT i fun v => localAtType (bin p u v) a)
def varyingBody (n : Nat) := lam (extType n) fun ext => lam (fixedType n) fun k =>
  lam (U n) fun i => lam (arr i (arr i (U n))) fun p => lam (U n) fun a =>
    let q := fun u v => localAtType (bin p u v) a
    let t := piT i fun u => piT i (q u)
    lam t fun f => lam t fun g =>
      let w := bin ext i (lam i fun u => piT i (q u))
      app (bin w f g) (lam i fun u =>
        app (bin (bin ext i (lam i (q u))) (app f u) (app g u)) (lam i fun v =>
          bin (bin k (bin p u v) a) (bin f u v) (bin g u v)))
def varyingInputs (n : Nat) := arr (extType n) (arr (fixedType n) (varyingType n))

theorem fixedBodyTyped :
    Every .empty (fixedBody 0).read (fixedInputs 0).read :=
  verified (t := fixedBody 0) (a := fixedInputs 0) 80 (by unfold derivable; decide +kernel)
theorem varyingBodyTyped :
    Every .empty (varyingBody 0).read (varyingInputs 0).read :=
  verified (t := varyingBody 0) (a := varyingInputs 0) 80 (by unfold derivable; decide +kernel)

def fixedProof := bin (fixedBody 0) extProof contractProof
def varyingProof := bin (varyingBody 0) extProof fixedProof
theorem fixedTyped : Every .empty fixedProof.read (fixedType 0).read :=
  (fixedBodyTyped.app funext).app contractTyped
theorem varyingTyped : Every .empty varyingProof.read (varyingType 0).read :=
  (varyingBodyTyped.app funext).app fixedTyped

end Selection
end RSTT.FlatParameters.Derivation
