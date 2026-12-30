import FlatParameters.PathNull
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace PointedRezk
open Script Sorting


def idType (i : Nat) := piT (U i) fun t => piT (U i) fun a =>
  arr (localType t a) (piT a fun x => piT a fun y => noVariation t (path x y))


def idBody (i : Nat) := lam (recoverType i) fun lift =>
  lam (compareType i) fun point => lam (strongType i) fun str =>
  lam (U i) fun t => lam (U i) fun a => lam (localType t a) fun h =>
  lam a fun x => lam a fun y =>
    let c := con t a
    let s := bin (bin str t (lam t fun _ => a)) (app c x) (app c y)
    let source := path (app c x) (app c y)
    let dest := arr t (path x y)
    let d := lam dest (constantOn t)
    let v := lam source fun p => app (bin (bin point t a) h y) (pair (toY t a y) x p)
    bin (bin (bin lift source dest) (align i t a x y) s) d v
def idInputs (i : Nat) := arr (recoverType i) (arr (compareType i) (arr (strongType i) (idType i)))

theorem idBodyTyped :
    Every .empty (idBody 0).read (idInputs 0).read :=
  verified (t := idBody 0) (a := idInputs 0) 80 (by unfold derivable; decide +kernel)

def idProof := app (bin (idBody 0) (recover 0) comparison) strongProof

theorem idTyped : Every .empty idProof.read (idType 0).read :=
  ((idBodyTyped.app recoverTyped).app comparisonTyped).app strongTyped

end PointedRezk
end RSTT.FlatParameters.Derivation
