import FlatParameters.LimitCancel
import FlatParameters.FixedRestriction

/-! Composition with its prescribed forward map in the ordinary fragment. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor
open Script Sorting

open Limits
def arrows (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (U n) fun z =>
  b (arr x y) fun f => b (arr y z) fun g =>
  b (eqv x y f) fun e => b (eqv y z g) (k x y z f g e)
def twice (x f g : Script) := lam x fun t => app g (app f t)
def composeType (n : Nat) := arrows n piT fun x _ z f g _ _ => eqv x z (twice x f g)
def composeBody (n : Nat) := lam (qinvType n) fun q =>
  arrows n lam fun x y z f g e d =>
    let r := lam z fun u => inverse e (inverse d u)
    let h := twice x f g
    let l := lam x fun t =>
      joinPath n x (app r (app h t)) (inverse e (app f t)) t
        (ap (lam y (inverse e)) (unit y g d (app f t))) (unit x f e t)
    let j := lam z fun u =>
      joinPath n z (app h (app r u)) (app g (inverse d u)) u
        (ap g (counit e (inverse d u))) (counit d u)
    bin (bin (bin q x z) h r) l j
def composeArgs (n : Nat) := arr (qinvType n) (composeType n)
theorem composeBodyTyped : Every .empty (composeBody 0).read (composeArgs 0).read :=
  verified (t := composeBody 0) (a := composeArgs 0) 80 (by unfold derivable; decide +kernel)



def composite := Expr.two .app (shift 0 (composeBody 0).read) (qinvRule 0).read
theorem compositeTyped (Γ : Env) : Judges Γ composite (composeType 0).read := by
  have m : Judges Γ (shift 0 (composeBody 0).read)
      ((qinvType 0).read.fn (composeType 0).read) := composeBodyTyped.closed 0 Γ
  exact m.applyFn (qinv Γ 0)
end Factor
end RSTT.FlatParameters.Derivation
