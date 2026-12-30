import FlatParameters.MarkedGraph
import FlatParameters.BoundaryReturns

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def started (a e z m : Script) := sig (Inverses.draw a z m) fun r =>
  prod (Inverses.atTop a e z m r) (Inverses.units a z m r)

def graphType (n : Nat) := Segment.signature n piT fun b z l f g =>
  arr (round b z l f g) (arr (coords b z l g) (piT (U n) fun v =>
  piT (arr v b) fun h => piT (U n) fun a => piT a fun t => piT a fun e =>
  arr (traced a t e z v (lam v fun j => app f (app h j)) (lam v fun j => app g (app h j)))
    (started a e z (edges z b v h l))))

def graphBody (n : Nat) := lam (honestType n) fun pathOf =>
  lam (topType n) fun top => lam (identityType n) fun loop =>
  Segment.signature n lam fun b z l f g =>
  lam (round b z l f g) fun δ => lam (coords b z l g) fun ε =>
  lam (U n) fun v => lam (arr v b) fun h => lam (U n) fun a => lam a fun t => lam a fun e =>
  lam (traced a t e z v (lam v fun j => app f (app h j)) (lam v fun j => app g (app h j))) fun j =>
    let base := fun k => app (bin (bin k b z) l f) g
    let args := fun k => app (bin (bin (bin (base k) v h) a t) e (fst j)) (snd j)
    let m := edges z b v h l
    let r := realize z b v h l (fst j)
    let p := app (args top) ε
    let i := app (args loop) (app (base pathOf) δ)
    pair (started a e z m) r (pair (prod (Inverses.atTop a e z m r)
      (Inverses.units a z m r)) p i)
def graphInputs (n : Nat) := arr (honestType n) (arr (topType n) (arr (identityType n) (graphType n)))

def secondType (n : Nat) := Vertical.context n piT fun s a p x =>
  coords (Vertical.flagged s p x) (fiberT s p x) (rlabel n s a p x) (rhs n s a p x)
def secondBody (n : Nat) := lam (Vertical.secondType n) fun k =>
  Vertical.context n lam fun s a p x =>
    let d := fiberT s p x
    lam d fun v => lam d fun w => bin (bin (bin k s a) p x) v w
def secondInputs (n : Nat) := arr (Vertical.secondType n) (secondType n)

theorem graphBodyTyped : Every .empty (graphBody 0).read (graphInputs 0).read :=
  verified (t := graphBody 0) (a := graphInputs 0) 80 (by unfold derivable; decide +kernel)

theorem secondBodyTyped : Every .empty (secondBody 0).read (secondInputs 0).read :=
  verified (t := secondBody 0) (a := secondInputs 0) 80 (by unfold derivable; decide +kernel)


def graph := app (bin (graphBody 0) (honestProof 0) (topOp 0)) (identityOp 0)
def secondProof := app (secondBody 0) Vertical.returned
theorem graphTyped : Every .empty graph.read (graphType 0).read :=
  ((graphBodyTyped.app honestProofTyped).app topOpTyped).app identityOpTyped
theorem secondTyped : Every .empty secondProof.read (secondType 0).read :=
  secondBodyTyped.app Vertical.returnedTyped

end Segment
end RSTT.FlatParameters.Derivation
