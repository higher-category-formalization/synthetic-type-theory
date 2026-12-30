import FlatParameters.LimitProduct

/-! A retract of a restriction equivalence is an equivalence. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT Script Sorting Limits
set_option maxRecDepth 20000
set_option maxHeartbeats 3100000

def squareData (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (U n) fun u => b (U n) fun v =>
  b (arr x y) fun f => b (arr u v) fun g =>
  b (arr u x) fun s => b (arr v y) fun t => b (arr x u) fun r => b (arr y v) fun w =>
  b (eqv x y f) (k x y u v f g s t r w)
def undoOn (u s r : Script) := piT u fun i => path (app r (app s i)) i
def commutes (u f g s t : Script) :=
  piT u fun i => path (app t (app g i)) (app f (app s i))
def retractType (n : Nat) := squareData n piT fun x _ u v f g s t r w _ =>
  arr (undoOn u s r) (arr (undoOn v t w)
    (arr (commutes u f g s t) (arr (commutes x g f r w) (eqv u v g))))

def retractBody (n : Nat) := lam (qinvType n) fun q =>
  squareData n lam fun x y u v f g s t r w h =>
    lam (undoOn u s r) fun l => lam (undoOn v t w) fun k =>
    lam (commutes u f g s t) fun a => lam (commutes x g f r w) fun b =>
    let m := lam v fun j => app r (inverse h (app t j))
    let left := lam u fun i =>
      let z := app s i
      let c := app t (app g i)
      let d := joinPath n x (inverse h c) (inverse h (app f z)) z
        (ap (asT (lam y (inverse h)) (arr y x)) (app a i)) (unit x f h z)
      joinPath n u (app m (app g i)) (app r z) i
        (ap r (asT d (path (inverse h c) z))) (app l i)
    let right := lam v fun j =>
      let z := inverse h (app t j)
      let c := app w (app t j)
      let p := joinPath n v (app g (app r z)) (app w (app f z)) c
        (reversePath n v (app w (app f z)) (app g (app r z)) (app b z))
        (ap w (counit h (app t j)))
      joinPath n v (app g (app m j)) c j p (app k j)
    bin (bin (bin q u v) g m) left right
def retractArgs (n : Nat) := arr (qinvType n) (retractType n)

theorem retractChecked : Every .empty (retractBody 0).read (retractArgs 0).read :=
  verified (t := retractBody 0) (a := retractArgs 0) 95 (by unfold derivable; decide +kernel)

def retractOp := Expr.two .app (shift 0 (retractBody 0).read) (qinvRule 0).read
theorem retractTyped (Γ : Env) : Judges Γ retractOp (retractType 0).read := by
  have h : Judges Γ (shift 0 (retractBody 0).read)
      ((qinvType 0).read.fn (retractType 0).read) := retractChecked.closed 0 Γ
  exact h.applyFn (qinv Γ 0)

end RSTT.FlatParameters.Derivation.GluingHorn
