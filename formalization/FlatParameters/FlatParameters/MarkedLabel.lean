import FlatParameters.MarkedCompute

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Marked
open Script Sorting Segment

def labelEquation (n : Nat) (c f x h v w p : Script) :=
  path (Vertical.move n c (app f v) (app f w) (ap f p) x (app h v)) (app h w)
def variableAt (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  d (U n) fun a => d (U n) fun c => d (arr a c) fun f => d c fun x =>
  d (piT a fun y => path (app f y) x) fun h =>
  d a fun v => d a fun w => d (path v w) (k a c f x h v w)

def labelType (n : Nat) := variableAt n piT fun _ c f x h v w p => labelEquation n c f x h v w p
def label (n : Nat) := variableAt n lam fun a c f x h v w p =>
  let m := lam a fun y => lam (path v y) (labelEquation n c f x h v y)
  elim n a v m (refl (app h v)) w p
theorem labelTyped : Every .empty (label 0).read (labelType 0).read :=
  verified (t := label 0) (a := labelType 0) 80 (by unfold derivable; decide +kernel)



end Marked
end RSTT.FlatParameters.Derivation
