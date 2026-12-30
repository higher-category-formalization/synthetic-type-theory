import TriangulatedModel.CylinderData

/-!
# Restriction to geometric pushout data

For any fibrant motive on the replacement the restriction of
dependent sections is a trivial fibration. The actual map between
the dependent products has an internal equivalence witness.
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


open Section

variable (f : A ⟶ X) (g : A ⟶ Y) (R : Replacement (rawSum f g))
    (M : Over R.q.left) [Fibration M.hom]
    [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]

theorem geometric : trivialFibrations _ (restrict R.i M).left :=
  restrict_trivial R.i M (raw_sharp f g (sharp A) (sharp X) (sharp Y)) (sharp R.q)

theorem geometric_witness :
    ∃ e : B ⟶ Fibers.isEquiv (restrict R.i M),
      e ≫ Fibers.proof (restrict R.i M) = 𝟙 _ :=
  is_equiv R.i M (raw_sharp f g (sharp A) (sharp X) (sharp Y)) (sharp R.q)

theorem eliminate {K : Over B} (d : Datum f g R M K) :
    ∃ h : K ⟶ allSections M, restrictData f g R M K h = d := by
  obtain ⟨a,l⟩ := surjective f g R M K d
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (geometric f g R M)
  have : Cofibration (initial.to K.left) := (cof_iff _).mpr inferInstance
  have sq : CommSq (initial.to _) (initial.to K.left) (restrict R.i M).left a.left :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let h : K ⟶ allSections M := Over.homMk sq.lift (by
    rw [← Over.w (restrict R.i M),← Category.assoc,sq.fac_right,Over.w])
  have e : h ≫ restrict R.i M = a := Over.OverMorphism.ext sq.fac_right
  exact ⟨h,by rw [restrictData,e,l]⟩

end HomotopyPushout
end RSTT.Triangulated
