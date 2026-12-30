import FlatParameters.Glue36BaseEndpoints

/-! Substitute the two endpoint calculations along one assignment to the chosen-line context. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Applied
open RelativeGluing (Product Map sub_Product sub_Map)
open Open (context x a F)

def X (s : Sub) := sub s (x 3)
def A (s : Sub) := sub s (a 3)
def B (s : Sub) := sub s (Open.target 3)
def map (s : Sub) := sub s (F 3)
def zero (s : Sub) := sub s Open.alongZero
def one (s : Sub) := sub s Open.alongOne
def axis (s : Sub) := A4.axis (X s) (A s) (B s) (map s)

variable {Γ : Env} {n : Nat} {s : Sub}
variable (hs : SubOK (context .empty n) Γ s)
include hs
theorem baseTyped : Judges Γ (X s) (.univ n) :=
  (Open.xReady .empty n).replace hs
theorem familyTyped : Judges Γ (A s) ((Product (X s)).fn (.univ 0)) := by
  have q : Judges (context .empty n) (a 3) ((Product (x 3)).fn (.univ 0)) := Open.aReady .empty n
  have t := q.replace hs
  rw [sub_fn,sub_Product] at t
  exact t
theorem targetTyped : Judges Γ (B s) ((Product (X s)).fn (.univ 0)) := by
  have q : Judges (context .empty n) (Open.target 3) ((Product (x 3)).fn (.univ 0)) :=
    Open.targetReady .empty n
  have t := q.replace hs
  rw [sub_fn,sub_Product] at t
  exact t
theorem mapTyped : Judges Γ (map s) (Map (Product (X s)) (A s) (B s)) := by
  have q : Judges (context .empty n) (F 3) (Map (Product (x 3)) (a 3) (Open.target 3)) :=
    Open.mapTyped .empty n
  have t := q.replace hs
  rw [sub_Map,sub_Product] at t
  exact t
theorem zeroTyped : Judges Γ (zero s) (axis s false) := by
  have t := (Open.alongZeroTyped .empty n).replace hs
  unfold Open.axis at t
  rw [A4.sub_axis] at t
  exact t
theorem oneTyped : Judges Γ (one s) ((Categories.pointRezk (Product (X s)) (A s)).fn
    ((Triangle.inner (Product (X s)) (A s)).fn (axis s true))) := by
  have q : Judges (context .empty n) Open.alongOne
      ((Categories.pointRezk (Product (x 3)) (a 3)).fn
        ((Triangle.inner (Product (x 3)) (a 3)).fn (Open.axis true))) :=
    Open.alongOneTyped .empty n
  have t := q.replace hs
  unfold Open.axis at t
  rw [sub_fn,Cocart.subR,sub_fn,Cocart.subInner,A4.sub_axis,sub_Product] at t
  exact t
end Applied

end RSTT.FlatParameters.Derivation.Glue36
