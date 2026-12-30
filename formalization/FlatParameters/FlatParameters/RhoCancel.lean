import FlatParameters.RhoActualFixed
import FlatParameters.LimitCancel

/-! Cancelling a postcomposed equivalence from a homotopy-commutative triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

namespace Cancel
open Limits (inverse unit counit)
def data (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (U n) fun z =>
  b (arr x y) fun f => b (arr y z) fun g => b (arr x z) fun h =>
  b (eqv y z g) fun e => b (eqv x z h) fun d =>
  b (piT x fun t => path (app g (app f t)) (app h t)) (k x y z f g h e d)
def result (n : Nat) := data n piT fun x y _ f _ _ _ _ _ => eqv x y f
def injective (n : Nat) := piT (U n) fun y => piT (U n) fun z =>
  piT (arr y z) fun g => arr (eqv y z g) (piT y fun i => piT y fun u =>
    arr (path (app g i) (app g u)) (path i u))
def reflect (n : Nat) := lam (U n) fun y => lam (U n) fun z =>
  lam (arr y z) fun g => lam (eqv y z g) fun e =>
  lam y fun i => lam y fun u => lam (path (app g i) (app g u)) fun p =>
    let v := inverse e (app g i)
    let c := inverse e (app g u)
    let left := reversePath n y v i (unit y g e i)
    let center := ap (lam z (inverse e)) p
    joinPath n y i c u (joinPath n y i v c left center) (unit y g e u)
theorem reflectChecked : Every .empty (reflect 0).read (injective 0).read :=
  verified (t := reflect 0) (a := injective 0) 80 (by unfold derivable; decide +kernel)
def proof (n : Nat) := lam (injective n) fun visible => lam (qinvType n) fun q =>
  data n lam fun x y z f g h e d p =>
    let r := lam y fun u => inverse d (app g u)
    let l := lam x fun w =>
      joinPath n x (app r (app f w)) (inverse d (app h w)) w
        (ap (lam z (inverse d)) (app p w)) (unit x h d w)
    let j := lam y fun u =>
      let t := app r u
      let i := app f t
      let pathInZ := joinPath n z (app g i) (app h t) (app g u) (app p t) (counit d (app g u))
      app (bin (bin (bin visible y z) g e) i u) pathInZ
    bin (bin (bin q x y) f r) l j
def args (n : Nat) := arr (injective n) (arr (qinvType n) (result n))
theorem checked : Every .empty (proof 0).read (args 0).read :=
  verified (t := proof 0) (a := args 0) 100 (by unfold derivable; decide +kernel)
def term (n : Nat) := Expr.two .app (shift n (app (proof 0) (reflect 0)).read) (qinvRule n).read
theorem termTyped (Γ : Env) (n : Nat) : Judges Γ (term n) (result n).read := by
  have u : Judges Γ (shift n (app (proof 0) (reflect 0)).read) ((qinvType n).read.fn (result n).read) :=
    (checked.app reflectChecked).closed n Γ
  exact u.applyFn (qinv Γ n)
end Cancel
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
