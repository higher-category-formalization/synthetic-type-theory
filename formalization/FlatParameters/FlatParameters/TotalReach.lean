import FlatParameters.TotalEncoding

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def back (y r e w : Script) := path (app (app e y) (app (app r y) w)) w
def fromFiber (s t f d : Script) := piT t fun y => arr (fiberT s f y) (app d y)
def intoFiber (s t f d : Script) := piT t fun y => arr (app d y) (fiberT s f y)
def retracts (s t f _d r e : Script) := piT t fun y => piT (fiberT s f y) (back y r e)
def origin (s f _d r e : Script) := piT s fun x =>
  back (app f x) r e (TotalReflection.canonical s f x)
def parameters (n : Nat) (k : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script) :=
  k (U n) fun s => k (U n) fun t => k (arr s t) fun f => k (arr t (U 0)) fun d =>
    k (fromFiber s t f d) fun r => k (intoFiber s t f d) (body s t f d r)
def reachType (n : Nat) := parameters n piT fun s t f d r e =>
  arr (origin s f d r e) (retracts s t f d r e)
def reach (n : Nat) := parameters n lam fun s t f d r e =>
  lam (origin s f d r e) fun k => lam t fun y =>
  let a := fiberT s f y
  let m := lam a (back y r e)
  let step := lam s fun x => lam (path (app f x) y) fun p =>
    let h := lam t fun v => lam (path (app f x) v) fun q =>
      back v r e (pair (fiberT s f v) x q)
    elim n t (app f x) h (app k x) y p
  lam a fun u => split u m step

theorem reachChecked0 : Every .empty (reach 0).read (reachType 0).read :=
  verified (t:=reach 0) (a:=reachType 0) 100 (by unfold derivable; decide +kernel)

theorem reachChecked1 : Every .empty (reach 1).read (reachType 1).read :=
  verified (t:=reach 1) (a:=reachType 1) 100 (by unfold derivable; decide +kernel)



end TotalContraction
end RSTT.FlatParameters.Derivation
