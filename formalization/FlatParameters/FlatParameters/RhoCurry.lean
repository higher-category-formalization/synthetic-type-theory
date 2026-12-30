import FlatParameters.RhoCoordinates

/-! Both inverse paths for the coordinate interpretation, by dependent function extensionality and the two Σ-eliminators. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual
def piExt (ext x p f g h : Script) := app (bin (bin ext x p) f g) h
def undo (ext back law a m p : Script) :=
  let d := triangle a m
  lam (overS d p) fun h =>
    let k := app (app (bin back a m) p) (app (curryMap a m p) h)
    let q := lam d fun t => path (app k t) (app h t)
    let g := lam a fun i => lam a fun j => lam (rel m i j) fun r =>
      app (bin (bin (bin law a m) p (app (curryMap a m p) h)) i j) r
    piExt ext d p k h (lam d (byParts a m q g))

def redo (ext back law a m p : Script) :=
  lam (curried a m p) fun g =>
    let k := app (curryMap a m p) (app (app (bin back a m) p) g)
    piExt ext a (lam a (atSecond a m p)) k g (lam a fun i =>
      piExt ext a (lam a (atWitness a m p i)) (app k i) (app g i) (lam a fun j =>
        piExt ext (rel m i j) (lam (rel m i j) fun r => app p (mk a m i j r))
          (bin k i j) (bin g i j) (lam (rel m i j) fun r => app (bin (bin (bin law a m) p g) i j) r)))

def coordinates := piT (U 0) fun a => piT (op a) fun m =>
  piT (arr (triangle a m) (U 0)) fun p =>
    eqv (overS (triangle a m) p) (curried a m p) (curryMap a m p)
def coordsBody := lam backward fun back => lam (computation back) fun β =>
  lam (extType 0) fun ext => lam (qinvType 0) fun inv =>
  lam (U 0) fun a => lam (op a) fun m =>
  lam (arr (triangle a m) (U 0)) fun p =>
    bin (bin (bin inv (overS (triangle a m) p) (curried a m p))
      (curryMap a m p) (app (bin back a m) p)) (undo ext back β a m p) (redo ext back β a m p)
def coordsType := piT backward fun b => arr (computation b) <| arr (extType 0) (arr (qinvType 0) coordinates)
theorem coordsChecked : Every .empty coordsBody.read coordsType.read :=
  verified (t := coordsBody) (a := coordsType) 125 (by unfold derivable; decide +kernel)
def coordsProof := evaluate (bin coordsBody extension reduced).read extProof.read (qinvRule 0).read
theorem coordinatesTyped (Γ : Env) : Judges Γ coordsProof coordinates.read :=
  ((((coordsChecked.app extended).app betaChecked).app funext).closed 0 Γ).app (qinv Γ 0)

end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
