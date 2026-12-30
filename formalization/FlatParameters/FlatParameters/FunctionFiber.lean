import FlatParameters.Fiberwise
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def plainPointType (i : Nat) := piT (U i) fun x => piT (U i) fun b =>
  piT (arr x b) fun f => piT (arr x b) fun g => equiv (path f g) (hom x f g)
def plainPoint (i : Nat) := lam (pointEquivType i) fun eq =>
  lam (U i) fun x => lam (U i) fun b => app (app eq x) (lam x fun _ => b)
def plainPointInputs (i : Nat) := arr (pointEquivType i) (plainPointType i)

def functionFiber (z x m g : Script) :=
  equiv (fiberT z m g) (sig z fun s => hom x (app m s) g)
def functionFiberType (i : Nat) := piT (U i) fun z => piT (U i) fun x => piT (U i) fun b =>
  piT (arr z (arr x b)) fun m => piT (arr x b) fun g => functionFiber z x m g

def functionFiberBody (i : Nat) := lam (overType i) fun tot => lam (plainPointType i) fun paths =>
  lam (U i) fun z => lam (U i) fun x => lam (U i) fun b =>
  lam (arr z (arr x b)) fun m => lam (arr x b) fun g =>
  let r := lam z fun s => path (app m s) g
  let t := lam z fun s => hom x (app m s) g
  let he := lam z fun s => app (app (app (app paths x) b) (app m s)) g
  app (app (app (app tot z) r) t) he

def functionFiberInputs (i : Nat) := arr (overType i) (arr (plainPointType i) (functionFiberType i))
theorem plainPointTyped :
    Every .empty (plainPoint 0).read (plainPointInputs 0).read :=
  verified (t := plainPoint 0) (a := plainPointInputs 0) 45 (by unfold derivable; decide +kernel)
theorem functionFiberBodyTyped :
    Every .empty (functionFiberBody 0).read (functionFiberInputs 0).read :=
  verified (t := functionFiberBody 0) (a := functionFiberInputs 0) 45 (by unfold derivable; decide +kernel)

def plainProof (i : Nat) := Expr.two .app (shift i (plainPoint 0).read) (pointProof i)
theorem plainTyped (Γ : Env) (i : Nat) :
    Judges Γ (plainProof i) (plainPointType i).read := by
  have t : Judges Γ (shift i (plainPoint 0).read)
      ((pointEquivType i).read.fn (plainPointType i).read) := plainPointTyped.closed i Γ
  exact t.applyFn (pointTyped Γ i)

def functionProof (i : Nat) := evaluate (shift i (functionFiberBody 0).read)
  (overProof i) (plainProof i)
theorem functionTyped (Γ : Env) (i : Nat) :
    Judges Γ (functionProof i) (functionFiberType i).read := by
  have t : Judges Γ (shift i (functionFiberBody 0).read)
      ((overType i).read.fn ((plainPointType i).read.fn (functionFiberType i).read)) :=
    functionFiberBodyTyped.closed i Γ
  exact (t.applyFn (overTyped Γ i)).applyFn (plainTyped Γ i)

end RSTT.FlatParameters.Derivation
