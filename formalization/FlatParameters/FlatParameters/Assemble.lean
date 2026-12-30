import FlatParameters.QinvRule
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def gather (a p q : Script) :=
  lam (combine a p q) fun s =>
    pair (collect a p q) (lam a fun x => fst (app s x)) (lam a fun x => snd (app s x))
def assemble (a p q : Script) :=
  lam (collect a p q) fun t =>
    lam a fun x => pair (sig (app p x) (app (app q x)))
      (app (fst t) x) (app (snd t) x)

def families (i : Nat) (m : Script → Script → Script → Script) :=
  piT (U i) fun a => piT (arr a (U i)) fun p => piT (familyType i a p) (m a p)

def leftType (i : Nat) := families i fun a p q =>
  triangles (combine a p q) (assemble a p q) (gather a p q)
def rightType (i : Nat) := families i fun a p q =>
  triangles (collect a p q) (gather a p q) (assemble a p q)

def leftBody (i : Nat) := lam (extType i) fun ext =>
  lam (U i) fun a => lam (arr a (U i)) fun p => lam (familyType i a p) fun q =>
  let d := fun x => sig (app p x) (app (app q x))
  let eval := app (app ext a) (lam a d)
  lam (combine a p q) fun s =>
    let t := app (assemble a p q) (app (gather a p q) s)
    let paths := lam a fun x =>
      let reconstruct := fun z => pair (d x) (fst z) (snd z)
      split (app s x) (lam (d x) fun z => path (reconstruct z) z)
        (lam (app p x) fun u => lam (app (app q x) u) fun v => refl (pair (d x) u v))
    app (app (app eval t) s) paths

def leftInputs (i : Nat) := arr (extType i) (leftType i)

theorem leftBodyTyped :
    Every .empty (leftBody 0).read (leftInputs 0).read :=
  verified (t := leftBody 0) (a := leftInputs 0) 80 (by unfold derivable; decide +kernel)

def leftProof := app (leftBody 0) extProof
theorem leftTyped : Every .empty leftProof.read (leftType 0).read :=
  leftBodyTyped.app funext

end RSTT.FlatParameters.Derivation
