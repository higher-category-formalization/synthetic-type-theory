import Reedy.Segal

/-! The input to A.21 may be a Mathlib bisimplicial set directly. -/
open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

def present (X : BisimplicialSet.{u}) : obj (dataOf X) ≅ X :=
  Functor.curry.mapIso (presentation (Functor.uncurry.obj X)) ≪≫
    (Functor.currying.unitIso.app X).symm

theorem native_horns (X : Double.{u}) :
    HornCondition (obj X) ↔ IsReedyTrivialFibration (a22Map (obj X)) := by
  exact (condition X).trans ((Weighted.shape_horns X).symm.trans ((Weighted.shape_matching X).trans
    ((matching _).trans (trivial_iso (a22Iso X)))))

theorem condition_iso {X Y : BisimplicialSet.{u}} (e : X ≅ Y) :
    HornCondition X ↔ HornCondition Y := by
  unfold HornCondition
  refine forall_congr' fun n => forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact MorphismProperty.arrow_mk_iso_iff _ (CategoryTheory.Arrow.isoMk
    ((horizontalWeightedLimitFunctor _).mapIso e)
    ((horizontalWeightedLimitFunctor _).mapIso e)
    ((horizontalRestrictionNatTrans (SSet.horn (n+2) i).ι).naturality e.hom))

theorem native_a21 (X : BisimplicialSet.{u}) :
    IsSegalSpace X ↔ IsReedyFibrant X ∧ IsReedyTrivialFibration (a22Map X) := by
  let e := present X
  have t : CategoryTheory.Arrow.mk (a22Map (obj (dataOf X))) ≅
      CategoryTheory.Arrow.mk (a22Map X) :=
    CategoryTheory.Arrow.isoMk ((ihom _).mapIso e) ((ihom _).mapIso e)
      ((MonoidalClosed.pre (verticallyDiscrete.map central)).naturality e.hom)
  exact and_congr_right fun _ => (condition_iso e).symm.trans
    ((native_horns (dataOf X)).trans (trivial_iso t))

end
end RSTT.Simplicial.Transfer.Reedy
