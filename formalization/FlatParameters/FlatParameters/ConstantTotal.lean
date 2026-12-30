import FlatParameters.ConstantSections
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace PointedRezk
open Script Sorting


def inTotal (t a p f : Script) :=
  let e := sig a (app p)
  piT (piT t fun j => app p (app f j)) fun v =>
    constantOn t (lam t fun j => pair e (app f j) (app v j))

def totalType (i : Nat) := piT (U i) fun t => piT (U i) fun a =>
  piT (arr a (U i)) fun p => arr (contractMaps t a)
    (arr (piT a fun x => noVariation t (app p x)) (piT (arr t a) (inTotal t a p)))

def totalBody (i : Nat) := lam (U i) fun t => lam (U i) fun a =>
  lam (arr a (U i)) fun p => lam (contractMaps t a) fun h =>
  lam (piT a fun x => noVariation t (app p x)) fun k =>
    let e := sig a (app p)
    lam (arr t a) fun f =>
      let b := app h f
      let x := fst b
      let m := lam (arr t a) (inTotal t a p)
      let u := lam (arr t (app p x)) fun v => lam t fun j => lam t fun l =>
        ap (lam (app p x) (pair e x)) (bin (bin k x v) j l)
      transport i (arr t a) m (app (con t a) x) u f (snd b)

def proxy (e w j : Script) := pair e (fst (app w j)) (snd (app w j))
def restore (a p v : Script) :=
  let e := sig a (app p)
  split v (lam e fun z => path (pair e (fst z) (snd z)) z)
    (lam a fun x => lam (app p x) fun y => refl (pair e x y))

def sigmaType (i : Nat) := piT (U i) fun t => piT (U i) fun a =>
  piT (arr a (U i)) fun p => arr (contractMaps t a)
    (arr (piT a fun x => noVariation t (app p x)) (noVariation t (sig a (app p))))

def sigmaBody (i : Nat) := lam (totalType i) fun tot =>
  lam (U i) fun t => lam (U i) fun a =>
  lam (arr a (U i)) fun p => lam (contractMaps t a) fun h =>
  lam (piT a fun x => noVariation t (app p x)) fun k =>
    let e := sig a (app p)
    let m := app (bin (bin tot t a) p h) k
    lam (arr t e) fun w => lam t fun j => lam t fun l =>
      let f := lam t fun r => fst (app w r)
      let d := lam t fun r => snd (app w r)
      let b := proxy e w j
      let c := proxy e w l
      let u := app w j
      let v := app w l
      joinPath i e u b v (reversePath i e b u (restore a p u))
        (joinPath i e b c v (bin (bin m f d) j l) (restore a p v))

def sigmaInputs (i : Nat) := arr (totalType i) (sigmaType i)
theorem totalBodyTyped :
    Every .empty (totalBody 0).read (totalType 0).read :=
  verified (t := totalBody 0) (a := totalType 0) 80 (by unfold derivable; decide +kernel)
theorem sigmaBodyTyped :
    Every .empty (sigmaBody 0).read (sigmaInputs 0).read :=
  verified (t := sigmaBody 0) (a := sigmaInputs 0) 80 (by unfold derivable; decide +kernel)

def sigmaProof := app (sigmaBody 0) (totalBody 0)
theorem sigmaTyped : Every .empty sigmaProof.read (sigmaType 0).read :=
  sigmaBodyTyped.app totalBodyTyped

end PointedRezk
end RSTT.FlatParameters.Derivation
