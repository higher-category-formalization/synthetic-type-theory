import CoherentYoneda.Interval

/-! Compare actual induced maps through the arrows of one invertible diagram. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
namespace Interval
section
variable {X Y Z : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌)

abbrev hom (f : X ⟶ Y) (x y : X _⦋0⦌) :=
  HigherToposTheory.rightMappingSpace (f.app _ x) (f.app _ y)
abbrev act (f : X ⟶ Y) (x y : X _⦋0⦌) :=
  HigherToposTheory.rightMappingSpaceMap f x y

theorem post {T : SSet.{u}} (k : T ⟶ HigherToposTheory.rightMappingSpace x y) :
    (HigherToposTheory.rightMappingSpaceHomEquiv T (f.app _ x) (f.app _ y) (k ≫ act f x y)).val =
      (HigherToposTheory.rightMappingSpaceHomEquiv T x y k).val ≫ f := by
  rw [HigherToposTheory.rightMappingSpaceHomEquiv_naturality]
  unfold act HigherToposTheory.rightMappingSpaceMap
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc,← HigherToposTheory.rightMappingSpaceHomEquiv_naturality,Category.comp_id]

theorem comp (g : Y ⟶ Z) : act (f ≫ g) x y = act f x y ≫ act g (f.app _ x) (f.app _ y) := by
  apply (HigherToposTheory.rightMappingSpaceHomEquiv _ (g.app _ (f.app _ x)) (g.app _ (f.app _ y))).injective
  apply Subtype.ext
  rw [post g,← Category.id_comp (act f x y),post f,Category.assoc]
  exact ((Category.id_comp (act (f ≫ g) x y) ▸ post (f ≫ g) x y (𝟙 _)))

end

variable {X Y : SSet.{u}} [Y.Quasicategory]

def endIso (F : X ⟶ (ihom J).obj Y) (i : J _⦋0⦌) (x y : X _⦋0⦌) :
    toKanHomotopyCategory.obj (hom F x y) ≅
      toKanHomotopyCategory.obj (hom (F ≫ evalAtVertex i Y) x y) := by
  let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have t := ((SimplicialMap.isGeometricEquivalence_iff (evalAtVertex i Y)).mp
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr
      (evalEquivalence Y i))).1
  exact invert (act (evalAtVertex i Y) (F.app _ x) (F.app _ y))
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).mp t _ _))

theorem leg (F : X ⟶ (ihom J).obj Y) (i : J _⦋0⦌) (x y : X _⦋0⦌) :
    toKanHomotopyCategory.map (act F x y) ≫ (endIso F i x y).hom =
      toKanHomotopyCategory.map (act (F ≫ evalAtVertex i Y) x y) := by
  rw [comp,CategoryTheory.Functor.map_comp]
  rfl

theorem triangle {f g : X ⟶ Y} (h : AreHomotopic f g) (x y : X _⦋0⦌) :
    ∃ e : toKanHomotopyCategory.obj (hom f x y) ≅ toKanHomotopyCategory.obj (hom g x y),
      toKanHomotopyCategory.map (act f x y) ≫ e.hom = toKanHomotopyCategory.map (act g x y) := by
  obtain ⟨F,rfl,rfl⟩ := common h
  refine ⟨(endIso F _ x y).symm ≪≫ endIso F _ x y,?_⟩
  rw [Iso.trans_hom,Iso.symm_hom,← leg F _ x y,Category.assoc,Iso.hom_inv_id_assoc,leg]

end Interval

end
end RSTT.YonedaBridge
