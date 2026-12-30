import FlatParameters.FromLeft
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def pointEquivType (i : Nat) := piT (U i) fun a => piT (arr a (U i)) fun p =>
  let z := piT a (app p)
  piT z fun f => piT z fun g => equiv (path f g) (hom a f g)
def pointEquiv (i : Nat) := lam (strongType i) fun ext =>
  lam (U i) fun a => lam (arr a (U i)) fun p =>
  let z := piT a (app p)
  lam z fun f => lam z fun g =>
    pair (equiv (path f g) (hom a f g)) (happly i a p f g)
      (app (app (app (app ext a) p) f) g)

def overType (i : Nat) := piT (U i) fun a => piT (arr a (U i)) fun p =>
  piT (arr a (U i)) fun q =>
    arr (piT a fun x => equiv (app p x) (app q x))
      (equiv (sig a (app p)) (sig a (app q)))
def overBody (i : Nat) := lam (totalPackedType i) fun tot =>
  lam (U i) fun a => lam (arr a (U i)) fun p =>
  lam (arr a (U i)) fun q => lam (piT a fun x => equiv (app p x) (app q x)) fun k =>
  app (app (app (app (app tot a) p) q) (lam a fun x => fst (app k x)))
    (lam a fun x => snd (app k x))

def pointEquivInputs (i : Nat) := arr (strongType i) (pointEquivType i)
def overBodyInputs (i : Nat) := arr (totalPackedType i) (overType i)

theorem pointEquivTyped :
    Every .empty (pointEquiv 0).read (pointEquivInputs 0).read :=
  verified (t := pointEquiv 0) (a := pointEquivInputs 0) 80 (by unfold derivable; decide +kernel)
theorem overBodyTyped :
    Every .empty (overBody 0).read (overBodyInputs 0).read :=
  verified (t := overBody 0) (a := overBodyInputs 0) 80 (by unfold derivable; decide +kernel)

def pointProof (i : Nat) := Expr.two .app (shift i (pointEquiv 0).read) (shift i strongProof.read)
theorem pointTyped (Γ : Env) (i : Nat) : Judges Γ (pointProof i) (pointEquivType i).read := by
  have t : Judges Γ (shift i (pointEquiv 0).read) ((strongType i).read.fn (pointEquivType i).read) :=
    pointEquivTyped.closed i Γ
  exact t.applyFn (happlyEquivalence Γ i)

def overProof (i : Nat) := Expr.two .app (shift i (overBody 0).read) (totalPackedProof i)
theorem overTyped (Γ : Env) (i : Nat) : Judges Γ (overProof i) (overType i).read := by
  have t : Judges Γ (shift i (overBody 0).read) ((totalPackedType i).read.fn (overType i).read) :=
    overBodyTyped.closed i Γ
  exact t.applyFn (totalPackedTyped Γ i)

end RSTT.FlatParameters.Derivation
