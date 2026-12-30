import SpaceBridge.Decode
import SpaceBridge.Compare
import HigherToposTheory.Chapter5.HomotopyReflection

/-! The two classifying maps and the universal left fibration. -/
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

variable {T : SSet.{u+1}}

abbrev genericAt (a : T ⟶ codes.{u}) := (Over.pullback a).obj (Over.mk family)

/-- A single map over the classifier, inducing weak equivalences after arbitrary pullback. -/
theorem genericFamilyComparison : Rel (Over.mk family.{u}) (spec decodeSpaces) := by
  apply Rel.down
  exact (Rel.of_zigzag (smallLeftFibration_classification _ family_left)).trans
    ((Rel.of_zigzag (pointedSpacesPullback_zigzag_of_areHomotopic decode_diagram.symm)).trans
      (.iso (pointedSpacesValueUniverseLiftPullbackIso decodeSpaces).symm))

theorem genericFamilyAt (a : T ⟶ codes.{u}) :
    Rel (genericAt a) (spec (a ≫ decodeSpaces)) :=
  (genericFamilyComparison.change a).trans
    (.iso ((Over.pullbackComp a decodeSpaces).app (Over.mk pointedSpacesProjection)).symm)

def encodeAt (a : T ⟶ spaces.{u}) : spec a ≅ genericAt (a ≫ encodeSpaces) :=
  (Over.pullback a).mapIso
    (CategoryTheory.Over.isoMk (encode_pullback.{u}).isoPullback (encode_pullback.{u}).isoPullback_hom_snd :
      Over.mk pointedSpacesProjection.{u} ≅ genericAt encodeSpaces) ≪≫
    ((Over.pullbackComp a encodeSpaces).app (Over.mk family)).symm

theorem classifyUnique {f g : T ⟶ spaces.{u}} (h : Rel (spec f) (spec g)) :
    AreHomotopic f g := by
  let s := spacesValueUniverseLift.{u}
  have eq (k : T ⟶ spaces.{u}) (a : Rel (spec f) (spec k)) :
      AreHomotopic (L.map k ≫ s) (straight (spec f).hom) := by
    obtain ⟨v,hv⟩ := (Rel.up (spec_left f) (spec_left k) a).trans
      (.iso (pointedSpacesValueUniverseLiftPullbackIso k))
    exact areHomotopic_smallLeftFibrationDiagram _ (spec_left f) _ v (fun t => hv t)
  let : (L.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).mpr inferInstance
  exact areHomotopic_of_uliftFunctor_map (AreHomotopic.of_comp_isFullyFaithful
    spacesValueUniverseLift_isFullyFaithful ((eq f (.iso (.refl _))).trans (eq g h).symm))

theorem encode_decode : AreHomotopic (encodeSpaces.{u} ≫ decodeSpaces) (𝟙 _) := by
  have a := (Rel.iso (CategoryTheory.Over.isoMk (encode_pullback.{u}).isoPullback
    (encode_pullback.{u}).isoPullback_hom_snd : Over.mk pointedSpacesProjection.{u} ≅
      genericAt encodeSpaces)).trans (genericFamilyAt encodeSpaces)
  exact (classifyUnique ((Rel.iso (Over.pullbackId.app _)).trans a)).symm

/-- Every small Kan complex has a code whose actual fiber represents it. -/
def name (A : KanCat.{u}) := encodeSpaces.app (op ⦋0⦌) (spaces.ofKan A)

def represented (A : KanCat.{u}) : L.obj A.obj ⟶ fiber family (name A) :=
  let v := (SSet.const (spaces.ofKan A) : Δ[0] ⟶ spaces.{u})
  let h := ((IsPullback.of_hasPullback v pointedSpacesProjection).flip.paste_horiz
    encode_pullback)
  liftedSpaceToPointedFiber A ≫ h.isoPullback.hom ≫
    eqToHom (congrArg (fun f : Δ[0] ⟶ codes.{u} => pullback family f) (SSet.const_comp (spaces.ofKan A) encodeSpaces))

theorem represented_weak (A : KanCat.{u}) : W (represented A) := by
  unfold represented
  dsimp only
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse _))
    (simplicialGeometricWeakEquivalences.of_isIso _)

end
end RSTT.Simplicial.SpaceBridge
