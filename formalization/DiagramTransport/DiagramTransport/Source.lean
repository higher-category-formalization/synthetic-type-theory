import DiagramTransport.Lift
import DiagramTransport.Output

/-! Relate any two classifiers by an actual pullback, including the source
over the entire test object. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open SpaceBridge.Transport
namespace Real
variable {B : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})
  (F G : B ⟶ spaces.{u}) (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces)

abbrev classifierSquare (F : B ⟶ spaces.{u}) :=
  (IsPullback.of_hasPullback pointedSpacesProjection F).paste_horiz encode_pullback

def sourceIso (a : Hom (context B) Spaces.{u}) (F : B ⟶ spaces.{u})
    (ha : row a = F ≫ encodeSpaces) : P a ≅ pullback pointedSpacesProjection F :=
  (show IsPullback (point a) (drop a) family (F ≫ encodeSpaces) from ha ▸ pb a).isoPullback ≪≫
    (classifierSquare F).isoPullback.symm

include ha in
theorem input_point : (sourceIso a F ha).hom ≫ pullback.fst _ _ ≫ encodePoints = point a := by
  unfold sourceIso
  rw [Iso.trans_hom,Category.assoc,Iso.symm_hom,IsPullback.isoPullback_inv_fst,
    IsPullback.isoPullback_hom_fst]

include ha in
theorem input_drop : (sourceIso a F ha).hom ≫ pullback.snd _ _ = drop a := by
  unfold sourceIso
  rw [Iso.trans_hom,Category.assoc,Iso.symm_hom,IsPullback.isoPullback_inv_snd,
    IsPullback.isoPullback_hom_snd]

def out (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces) :
    sectionSpace pointedSpacesProjection (diagramSourceProjection pointedSpacesProjection F ≫ G) ≅
      sections a b := by
  have e : (sourceIso a F ha).hom ≫ (diagramSourceProjection pointedSpacesProjection F ≫ G) ≫
      encodeSpaces = proj a ≫ row b := by
    rw [diagramSourceProjection,Category.assoc,← Category.assoc,input_drop,← hb]
    rfl
  let _ := Output.iso encode_pullback _ _ _ e
  exact asIso (Output.change encode_pullback _ _ _ e)
include ha hb in
theorem out_run {K : SSet.{u+1}} (t : K ⟶
    sectionSpace pointedSpacesProjection (diagramSourceProjection pointedSpacesProjection F ≫ G)) :
    Sections.run (t ≫ (out a b F G ha hb).hom) =
      (sourceIso a F ha).hom ▷ K ≫ Sections.run t ≫ encodePoints :=
  Output.run_change encode_pullback (sourceIso a F ha) _ _ (by
    rw [diagramSourceProjection,Category.assoc,← Category.assoc,input_drop,← hb]; rfl) t

end Real

end
end RSTT.Simplicial.DiagramTransport
