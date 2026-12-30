import TriangulatedModel.SharpCylinder

/-!
# The double mapping cylinder

Attach the left side of the span to one end of the cylinder.
The other end remains a mono, as can be seen at every cell by
collapsing the attached side to a fresh point. Attach the right
side at this mono. The resulting display is sharp.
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

open MonoidalCategory

variable (f : A ⟶ X) (g : A ⟶ Y)

abbrev half := pushout (enter A false) f
abbrev firstLeg : X ⟶ half f := pushout.inr _ _
abbrev initialPart : cyl A ⟶ half f := pushout.inl _ _
abbrev remaining : A ⟶ half f := enter A true ≫ initialPart f

theorem first_square : IsPushout (enter A false) f (initialPart f) (firstLeg f) :=
  IsPushout.of_hasPushout _ _

theorem remaining_mono : Mono (remaining f).left := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  intro P
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  let U := (A.left.obj P).obj d
  let tag (b : Bool) := (Identity.vertex.{u} b).app d PUnit.unit
  have ne : tag false ≠ tag true := by
    intro h
    have em : Mono endInclusion.{u} := inferInstance
    have m := (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp em d)
    have e : (chooseEnd false).app d PUnit.unit = (chooseEnd true).app d PUnit.unit := m h
    exact Bool.false_ne_true (congrArg ULift.down e)
  let value : ((cyl A).left.obj P).obj d ⟶ Option U :=
    ↾fun z => if z.1 = tag true then some z.2 else none
  let other : (X.left.obj P).obj d ⟶ Option U := ↾fun _ => none
  have s := (((Over.forget B).map_isPushout (first_square f)).app P).app d
  have e : (((enter A false).left).app P).app d ≫ value = (f.left.app P).app d ≫ other := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ite_eq_right ne
  let v := s.desc value other e
  have detect (x : U) : v (((remaining f).left.app P).app d x) = some x := by
    have eq := ConcreteCategory.congr_hom (s.inl_desc value other e)
      ((((enter A true).left).app P).app d x)
    exact eq.trans (ite_eq_left rfl)
  intro x y h
  exact Option.some.inj (((detect x).symm.trans (congrArg v h)).trans (detect y))

abbrev rawSum := pushout (remaining f) g
abbrev includeHalf : half f ⟶ rawSum f g := pushout.inl _ _
abbrev left : X ⟶ rawSum f g := firstLeg f ≫ includeHalf f g
abbrev right : Y ⟶ rawSum f g := pushout.inr _ _
abbrev joint : cyl A ⟶ rawSum f g := initialPart f ≫ includeHalf f g

theorem second_square :
    IsPushout (remaining f) g (includeHalf f g) (right f g) := IsPushout.of_hasPushout _ _

theorem start : enter A false ≫ joint f g = f ≫ left f g := by
  rw [joint,left,← Category.assoc,(first_square f).w,Category.assoc]

theorem finish : enter A true ≫ joint f g = g ≫ right f g := by
  rw [joint,← Category.assoc]
  exact (second_square f g).w

theorem raw_sharp (ha : Sharp A) (hx : Sharp X) (hy : Sharp Y) : Sharp (rawSum f g) := by
  have := remaining_mono f
  exact glue (second_square f g) ha
    (glue (first_square f) ha (tensor_sharp _ _ ha) hx) hy

end HomotopyPushout
end RSTT.Triangulated
