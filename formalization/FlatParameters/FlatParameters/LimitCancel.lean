import FlatParameters.QinvRule
import FlatParameters.TrianglePath

/-! If f and h are equivalences and g ∘ f is homotopic to h, then g is an equivalence. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def inverse (e y : Script) := fst (fst (app e y))
def counit (e y : Script) := snd (fst (app e y))
def unit (a f e x : Script) :=
  let y := app f x
  let t := fiberT a f y
  ap (lam t fst) (app (snd (app e y)) (pair t x (refl y)))
def args (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (U n) fun z =>
  b (arr x y) fun f => b (arr y z) fun g => b (arr x z) fun h =>
  b (eqv x y f) fun e => b (eqv x z h) fun d =>
  b (piT x fun t => path (app g (app f t)) (app h t)) (k x y z f g h e d)

def conclusion (n : Nat) := args n piT fun _ y z _ g _ _ _ _ => eqv y z g
def cancelType (n : Nat) := arr (qinvType n) (conclusion n)
def cancel (n : Nat) := lam (qinvType n) fun q =>
  args n lam fun x y z f g h e d p =>
    let r := lam z fun u => app f (inverse d u)
    let l := lam y fun v =>
      let t := inverse e v
      let i := app g (app f t)
      let β := joinPath n z (app g v) i (app h t)
        (reversePath n z i (app g v) (ap g (counit e v))) (app p t)
      let α := joinPath n y (app r (app g v)) (app r (app h t)) (app f t)
        (ap (asT r (arr z y)) (asT β (path (app g v) (app h t)))) (ap f (unit x h d t))
      joinPath n y (app r (app g v)) (app f t) v α (counit e v)
    let j := lam z fun u =>
      joinPath n z (app g (app r u)) (app h (inverse d u)) u (app p (inverse d u)) (counit d u)
    bin (bin (bin q y z) g r) l j

theorem cancelTyped : Every .empty (cancel 0).read (cancelType 0).read :=
  verified (t := cancel 0) (a := cancelType 0) 80 (by unfold derivable; decide +kernel)


def cancelOp := Expr.two .app (shift 0 (cancel 0).read) (qinvRule 0).read
theorem cancelReady (Γ : Env) : Judges Γ cancelOp (conclusion 0).read := by
  have h : Judges Γ (shift 0 (cancel 0).read) ((qinvType 0).read.fn (conclusion 0).read) :=
    cancelTyped.closed 0 Γ
  exact h.applyFn (qinv Γ 0)
end Limits
end RSTT.FlatParameters.Derivation
