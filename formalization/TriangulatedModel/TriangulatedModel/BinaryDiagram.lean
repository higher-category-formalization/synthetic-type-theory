import TriangulatedModel.SmallDoubleCylinder
import TriangulatedModel.CylinderChange

/-!
# The raw coproduct and its small injective replacement

Form the pushout over the initial diagram. Every pullback of
the raw coproduct is still such a pushout.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}

namespace Binary
open Section


abbrev void (B : Cubes.{u}) : Over B := Over.mk (initial.to B)
def exclude (X : Over B) : void B ⟶ X :=
  Over.homMk (initial.to X.left) (initialIsInitial.hom_ext _ _)

theorem sharp_void (B : Cubes.{u}) : Sharp (void B) := by
  intro X Y i _
  have : IsIso (first (void B) X) := initialIsInitial.isIso_to _
  have : IsIso (first (void B) Y) := initialIsInitial.isIso_to _
  exact weakEquivalence_of_postcomp_of_fac (act_first i (void B))

def pulled_void (K : Over B) : IsInitial (pullback K.hom (void B).hom) :=
  IsInitial.ofStrict (second K (void B)) initialIsInitial

variable (X Y : Over B)
abbrev raw := pushout (exclude X) (exclude Y)
abbrev left : X ⟶ raw X Y := pushout.inl _ _
abbrev right : Y ⟶ raw X Y := pushout.inr _ _

theorem square : IsPushout (exclude X) (exclude Y) (left X Y) (right X Y) :=
  IsPushout.of_hasPushout _ _

theorem pulled (K : Over B) :
    IsPushout (sub K (exclude X)) (sub K (exclude Y))
      (sub K (left X Y)) (sub K (right X Y)) :=
  HomotopyPushout.sub_pushout K (square X Y)

theorem sharp_raw [Fibration X.hom] [Fibration Y.hom] : Sharp (raw X Y) := by
  have : Mono (exclude X).left := inferInstanceAs (Mono (initial.to X.left))
  exact HomotopyPushout.glue (square X Y) (sharp_void B) (sharp X) (sharp Y)

section
variable {C : Cubes.{u+1}} (L R : Over C) (hl : HasCode L.hom) (hr : HasCode R.hom)

include hl hr in
theorem raw_small : IsSmall (raw L R).hom :=
  small_glue (square L R) (((recognized _).mp hl).1) (((recognized _).mp hr).1)

include hl hr in
theorem raw_good : Sharp (raw L R) := by
  have := ((recognized _).mp hl).2
  have := ((recognized _).mp hr).2
  exact sharp_raw L R

def replace := smallFactor (raw L R) (raw_small L R hl hr) (raw_good L R hl hr)

theorem small : HasCode (replace L R hl hr).q.hom :=
  coded (raw L R) _ _

end
end Binary
end HomotopyPushout
end RSTT.Triangulated
