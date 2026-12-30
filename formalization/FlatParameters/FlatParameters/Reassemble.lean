import FlatParameters.Assemble
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def atImageType (i : Nat) := piT (U i) fun a => piT (U i) fun b =>
  piT (arr a b) fun f => piT (arr b a) fun g =>
  arr (triangles a g f) (piT a fun x => piT b fun y =>
    arr (path (app f x) y) (path (app f (app g y)) y))

def atImage (i : Nat) := lam (U i) fun a => lam (U i) fun b =>
  lam (arr a b) fun f => lam (arr b a) fun g =>
  lam (triangles a g f) fun l => lam a fun x => lam b fun y =>
  lam (path (app f x) y) fun q =>
    elim i b (app f x) (lam b fun t => lam (path (app f x) t) fun _ =>
      path (app f (app g t)) t) (ap f (app l x)) y q

def rightBody (i : Nat) := lam (pairTransportType i) fun liftPair =>
  lam (leftType i) fun retract => lam (atImageType i) fun triangle =>
  lam (U i) fun a => lam (arr a (U i)) fun p => lam (familyType i a p) fun q =>
  let e := combine a p q
  let b := collect a p q
  let d := piT a (app p)
  let pred := lam d fun f => lam a fun x => app (app q x) (app f x)
  let front := gather a p q
  let back := assemble a p q
  let left := app (app (app retract a) p) q
  let fromImage := app (app (app (app (app triangle e) b) front) back) left
  let goal := fun w => path (app front (app back w)) w
  lam b fun z => split z (lam b goal) (lam d fun f =>
    lam (rearrange a q f) fun h =>
      let ef := lam a (app f)
      let k := app (app (app liftPair d) a) pred
      let w := app (app (app (app k ef) f) (eta f)) h
      let t := lam a fun x =>
        pair (sig (app p x) (app (app q x))) (app f x) (app (fst w) x)
      app (app (app fromImage t) (pair b f h)) (snd w))

def rightInputs (i : Nat) :=
  arr (pairTransportType i) (arr (leftType i) (arr (atImageType i) (rightType i)))

theorem atImageTyped :
    Every .empty (atImage 0).read (atImageType 0).read :=
  verified (t := atImage 0) (a := atImageType 0) 80 (by unfold derivable; decide +kernel)
theorem rightBodyTyped :
    Every .empty (rightBody 0).read (rightInputs 0).read :=
  verified (t := rightBody 0) (a := rightInputs 0) 80 (by unfold derivable; decide +kernel)

def rightProof := app (app (app (rightBody 0) (pairTransport 0)) leftProof) (atImage 0)
theorem rightTyped : Every .empty rightProof.read (rightType 0).read :=
  ((rightBodyTyped.app pairTransportTyped).app leftTyped).app atImageTyped

end RSTT.FlatParameters.Derivation
