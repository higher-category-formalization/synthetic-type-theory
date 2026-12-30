import Parameters.Change
import Foundation.RSTT.Models.Shapes
import Foundation.RSTT.Models.Chain
import Foundation.RSTT.Simplicial.Comparison

/-!
# Changing sizes in the restriction map of RS 5.5

First change all three levels independently. A choice of ULift on a
fiber is an external comparison, not a rule of universe cumulativity.
-/

namespace Parameters

universe k l u α β γ v

variable {K : Type k} {L : Type l}

/-- The shape map in the larger presentation. -/
def raised (j : K → L) : ULift.{α} K → ULift.{β} L :=
  fun x => .up (j x.down)

def larger (A : L → Type u) : ULift.{β} L → Type (max γ u) :=
  fun x => ULift.{γ} (A x.down)

def sectionLift (A : L → Type u) :
    Iso ((x : L) → A x) ((x : ULift.{β} L) → larger.{l,u,β,γ} A x) where
  forward f x := .up (f x.down)
  backward f x := (f (.up x)).down
  left _ := rfl
  right _ := rfl

def liftSquare (j : K → L) (A : L → Type u) :
    Square (restrict j A) (restrict (raised.{k,l,α,β} j) (larger.{l,u,β,γ} A)) where
  source := sectionLift A
  target := sectionLift (fun x => A (j x))
  commute _ := rfl

/- A model of the simplicial theory supplies the map. No enumeration is needed. -/
namespace Horn

open RSTT RSTT.Interpretation RSTT.Simplicial

variable {M : Interpretation.{u} sig}

def Face (M : Interpretation.{u} sig) := { x // M.Contains horn₂₁ x }
def Triangle (M : Interpretation.{u} sig) := { x // M.Contains (simplex 2) x }

def inclusion (m : M.Models theory) (x : Face M) : Triangle M :=
  ⟨x.val, m.inclusion horn₂₁InSimplex x.property⟩

theorem invariant (m : M.Models theory) (A : Triangle M → Type v) :
    IsEquiv (restrict (inclusion m) A) ↔
      IsEquiv (restrict (raised.{u,u,α,β} (inclusion m)) (larger.{u,v,β,γ} A)) :=
  (liftSquare (inclusion m) A).isEquiv

def compare (m : M.Models theory) {A : Triangle M → Type v}
    (a : (x : Face M) → A (inclusion m x)) :
    Iso (Filler (inclusion m) A a)
      (Filler (raised.{u,u,α,β} (inclusion m)) (larger.{u,v,β,γ} A)
        (fun x => .up (a x.down))) :=
  (liftSquare (inclusion m) A).filler a

end Horn

end Parameters
