import DiagramTransport.Lift
import DiagramTransport.Prism
import CoherentYoneda.Change

/-! The concrete change from right mapping spaces in HCFP to the classified
arrows. The comparison covers the original prism, with its parameters. -/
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
open MonoidalClosed
variable {B : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})
  (F G : B ⟶ spaces.{u}) (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces)

theorem post {X Y : SSet.{v}} (K : SSet.{v}) {f : X ⟶ Y} {g : Y ⟶ X}
    (h : AreHomotopic (f ≫ g) (𝟙 _)) :
    AreHomotopic ((ihom K).map f ≫ (ihom K).map g) (𝟙 _) := by
  have e := RSTT.YonedaBridge.curryHom (AreHomotopic.comp_left ((ihom.ev K).app X) h)
  rw [← Functor.map_comp,← Category.id_comp ((ihom K).map (f ≫ g))]
  change AreHomotopic (MonoidalClosed.curry ((ihom.ev K).app X ≫ f ≫ g))
    (MonoidalClosed.curry ((ihom.ev K).app X ≫ 𝟙 X)) at e
  have u : (ihom.ev K).app X ≫ 𝟙 X = (ihom.ev K).app X := rfl
  rw [u,← uncurry_id_eq_ev,← uncurry_natural_right,MonoidalClosed.curry_uncurry,MonoidalClosed.curry_uncurry] at e
  exact e

abbrev postCode (B : SSet.{u+1}) := (ihom B).map encodeSpaces.{u}

theorem postCode_equivalence (B : SSet.{u+1}) : SSet.categoricalEquivalences (postCode B) := by
  let : ((ihom B).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj codes.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (SSet.categoricalEquivalences_iff_exists_inverse _).mpr ⟨(ihom B).map decodeSpaces,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (post B encode_decode),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (post B SpaceBridge.decode_encode)⟩

include ha in
theorem vertex : (postCode B).app _ (Cyl.vert F) = Cyl.vert (row a) :=
  (SSet.functionSpaceVertexEquiv_post F encodeSpaces).trans (congrArg Cyl.vert ha.symm)

def base (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces) :
    diagramRightMappingSpace F G ⟶ arrows a b :=
  (HigherToposTheory.rightMappingSpaceMap (postCode B) (Cyl.vert F) (Cyl.vert G) ≫
    eqToHom (by rw [vertex a F ha,vertex b G hb]) ≫
      rightMappingSpaceCylinderInclusion (Cyl.vert (row a)) (Cyl.vert (row b))) ≫
      (cylinders a b).hom

include ha hb in
theorem base_weak : W (base a b F G ha hb) := by
  let : ((ihom B).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj codes.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (cylinder_weak (postCode B) (postCode_equivalence B) (vertex a F ha) (vertex b G hb))
    (simplicialGeometricWeakEquivalences.of_isIso _)

include ha hb in
theorem base_path : path a b (base a b F G ha hb) =
    Cyl.eval (rightMappingSpaceCylinderInclusion (Cyl.vert F) (Cyl.vert G)) ≫ encodeSpaces := by
  have e := cylinderFamilyPrism_rightMappingMapTo (𝟙 _) (postCode B) (vertex a F ha) (vertex b G hb)
  simp only [Category.id_comp] at e
  rw [base,cylinders_path,Cyl.eval,e,postCode,uncurry_natural_right,Cyl.eval,Category.assoc]

end Real

end
end RSTT.Simplicial.DiagramTransport
