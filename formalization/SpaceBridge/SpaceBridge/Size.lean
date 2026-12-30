import SpaceBridge.Row
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant

/-! Size of the actual coherent nerve of pointed small spaces. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open MonoidalCategory Families.Universe

theorem smallOrdinal (n : SimplexCategory) (d : SimplexCategoryᵒᵖ) :
    Small.{u} ((ordinalGroupoidNerve.{u+1}.obj n).obj d) := by
  change Small.{u} (Fin (d.unop.len + 1) ⥤ Codiscrete (ULift.{u+1} (Fin (n.len+1))))
  apply small_of_injective (f := fun F i => (F.obj i).as.down)
  intro F G h
  exact CategoryTheory.Functor.ext (fun i => Codiscrete.ext (ULift.ext (congrFun h i)))
    (fun _ _ _ => Subsingleton.elim _ _)

/-- A lift through the pointed projection is determined by small data
in each degree, even though the category of all spaces is large. -/
theorem smallSections {K : SSet.{u+1}} (b : K ⟶ spaces.{u})
    (s : FunctorToTypes.Small.{u} K) :
    Small.{u} {f : K ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
      f ≫ pointedSpacesProjection = b} := by
  let P := pullback b pointedSpacesProjection
  have sp (d) : Small.{u} (P.obj d) := by
    let := s d
    exact small_pointedSpacesPullback_degree b d
  let encode := fun f : {f : K ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
      f ≫ pointedSpacesProjection = b} =>
    pullback.lift (𝟙 K) f.val ((Category.id_comp b).trans f.property.symm)
  have : Small.{u} (K ⟶ P) := by
    apply small_of_injective (f := fun f d (x : K.obj d) => f.app d x)
    intro f g h
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact congrFun (congrFun h d) x
  apply small_of_injective (f := encode)
  intro f g h
  apply Subtype.ext
  simpa only [encode,pullback.lift_snd] using congrArg (· ≫ pullback.snd b pointedSpacesProjection) h

abbrev native := coherentNerve.map pointedSpacesProjection.{u}

theorem smallNerve {m n : ℕ}
    (y : ((coherentNerve.obj spaces.{u}).obj (op ⦋m⦌)).obj (op ⦋n⦌)) :
    Small.{u} {x // (native.app (op ⦋m⦌)).app (op ⦋n⦌) x = y} := by
  let b := coherentNerveSimplexEquiv _ _ _ y
  have h := smallSections b (by
    intro d
    have := smallOrdinal.{u} ⦋n⦌ d
    exact small_prod.{u} (α := (Δ[m] : SSet.{u+1}).obj d)
      (β := (ordinalGroupoidNerve.obj ⦋n⦌).obj d))
  apply small_of_injective (f := fun x => (⟨coherentNerveSimplexEquiv _ _ _ x.val,
    (coherentNerveSimplexEquiv_map pointedSpacesProjection _ _ _).symm.trans
      (congrArg (coherentNerveSimplexEquiv _ _ _) x.property)⟩ : {f // f ≫ pointedSpacesProjection = b}))
  intro x y e
  exact Subtype.ext ((coherentNerveSimplexEquiv _ _ _).injective (congrArg Subtype.val e))

end
end RSTT.Simplicial.SpaceBridge
