import FlatParameters.DecoratedContraction

/-! For each local section with specified source, the type of pointed vertical triangles to any other section with that source is contractible. No local hypothesis is required at the target. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def mark (s p x : Script) := lam (Selection.boundary s p) (liftAt p x)
def vertical (s p t r x : Script) := along t (Selection.boundary s p) r (mark s p x)
def forget (s p t r x : Script) := project t (Selection.boundary s p) r (mark s p x)
def edges (i : Nat) (s a p t r x v w : Script) :=
  fiberT (vertical s p t r x) (forget s p t r x) (label i s a p x v w)

def localType (i : Nat) := Selection.parameters i piT fun s a p t r =>
  piT a fun x => piT (fiberT s p x) fun v =>
    arr (Selection.localAt s p t r (fst v)) (piT (fiberT s p x) fun w =>
      contr (edges i s a p t r x v w))

def localBody (i : Nat) := lam (liftType i) fun k =>
  Selection.parameters i lam fun s a p t r =>
    let b := Selection.boundary s p
    lam a fun x => lam (fiberT s p x) fun v =>
      lam (Selection.localAt s p t r (fst v)) fun l => lam (fiberT s p x) fun w =>
        let u := common i a p x v w
        app (act k t b r (mark s p x) (label i s a p x v w)) (bin l (fst w) u)

def localInputs (i : Nat) := arr (liftType i) (localType i)

theorem localBodyTyped : Every .empty (localBody 0).read (localInputs 0).read :=
  verified (t := localBody 0) (a := localInputs 0) 80 (by unfold derivable; decide +kernel)


def localProof := app (localBody 0) liftProof
theorem localTyped : Every .empty localProof.read (localType 0).read :=
  localBodyTyped.app liftTyped
end Vertical
end RSTT.FlatParameters.Derivation
