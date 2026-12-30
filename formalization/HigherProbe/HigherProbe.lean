import YonedaExamples
import HigherToposTheory.Chapter2.SimplicialWalkingArrow
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter2.OrdinalFirstFiberMate
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

/-!
# Nonidentity loops in a mapping space, before and after a fully faithful functor

Use the coherent nerve of the simplicial category with two objects and
a prescribed Kan complex K of arrows from the source to the target.
We compare its actual right mapping space to K, then apply the same
argument to the universe lift used by the Yoneda embedding.
-/

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
  (rightMappingSingular categoricalEquivalences_iff_kanComplex_and_isIso
    kanComplex_iff_quasicategory_and_isGroupoid)
open RSTT.YonedaBridge (U liftRight)
open scoped _root_.Simplicial

namespace RSTT.HigherProbe
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

abbrev RM {A : SSet.{u}} (x y : A _⦋0⦌) := rightMappingSpace x y

/-- A nonidentity endomorphism in the homotopy category. In a Kan complex
this is a nontrivial loop modulo homotopy relative to the endpoints. -/
def HasLoop (T : SSet.{u}) : Prop :=
  ∃ z : T.HomotopyCategory, ∃ a : z ⟶ z, a ≠ 𝟙 z

section Faithful

variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {F : A ⟶ B} (hf : SimplicialMap.IsFullyFaithful F) (x y : A _⦋0⦌)

abbrev image (F : A ⟶ B) (x y : A _⦋0⦌) := RM (F.app _ x) (F.app _ y)

include hf in
theorem weak : simplicialGeometricWeakEquivalences (rightMappingSpaceMap F x y) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1 hf x y)

/-- On Kan complexes a geometric weak equivalence induces an equivalence
of fundamental groupoids via the actual map of homotopy categories. -/
def fundamental {S T : SSet.{u}} [S.KanComplex] [T.KanComplex] (f : S ⟶ T)
    (h : simplicialGeometricWeakEquivalences f) : S.HomotopyCategory ≌ T.HomotopyCategory :=
  let hc := (categoricalEquivalences_iff_kanComplex_and_isIso f).2
    ⟨inferInstance, (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 h⟩
  let _ := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hc
  (SSet.mapHomotopyCategory f).asEquivalence

def onPaths : (RM x y).HomotopyCategory ≌ (image F x y).HomotopyCategory :=
  let _ := rightMappingSpace_kanComplex x y
  let _ := rightMappingSpace_kanComplex (F.app _ x) (F.app _ y)
  fundamental _ (weak hf x y)

include hf in
theorem preserves {z : (RM x y).HomotopyCategory} {g : z ⟶ z} (h : g ≠ 𝟙 z) :
    (SSet.mapHomotopyCategory (rightMappingSpaceMap F x y)).map g ≠ 𝟙 _ := by
  let J := (onPaths hf x y).functor
  exact fun e => h (J.map_injective (e.trans (J.map_id z).symm))

include hf in
theorem preserves_loop (h : HasLoop (RM x y)) : HasLoop (image F x y) := by
  obtain ⟨z,g,hg⟩ := h
  exact ⟨_,_,preserves hf x y hg⟩

end Faithful

/-- The coherent nerve of the simplicial walking arrow. -/
abbrev A (K : SSet.{u}) := simplicialNerveFunctor.obj (SimplicialWalkingArrow.asSCat K)

variable (K : SSet.{u})

private theorem unitKan : (𝟙_ SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  exact ⟨CartesianMonoidalCategory.toUnit _, CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩

private theorem emptyKan : ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let t := SSet.stdSimplex.obj₀Equiv.symm i
  have ht : t ∈ (SSet.horn.{u} (n+1) i).obj (op ⦋0⦌) := by
    apply (SSet.mem_horn_iff_notMem_range _ _).2
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,hj,fun ⟨_,h⟩ => hj h.symm⟩
  exact ((f.app (op ⦋0⦌) ⟨t,ht⟩).property : False).elim

variable [K.KanComplex]

theorem localKan (x y : SimplicialWalkingArrow.asSCat K) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  obtain ⟨b⟩ := x
  obtain ⟨c⟩ := y
  cases b <;> cases c
  · exact unitKan
  · exact inferInstanceAs K.KanComplex
  · exact emptyKan
  · exact unitKan

instance quasi : (A K).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u} (SimplicialWalkingArrow.asSCat K)) _ _
    (fun x y => localKan K (ForgetEnrichment.to SSet x) (ForgetEnrichment.to SSet y))

abbrev src : (A K) _⦋0⦌ :=
  (coherentNerveVertexEquiv (SimplicialWalkingArrow.asSCat K)).symm
    (SimplicialWalkingArrow.source K)

abbrev tgt : (A K) _⦋0⦌ :=
  (coherentNerveVertexEquiv (SimplicialWalkingArrow.asSCat K)).symm
    (SimplicialWalkingArrow.target K)

abbrev Q := rightMappingSingular coherentRealizationObjectsIso.{u}

def identify : RM (src K) (tgt K) ≅ Q.obj K :=
  coherentNerveRightMappingIsoOfObjects (C := SimplicialWalkingArrow.asSCat K)
    (SimplicialWalkingArrow.source K) (SimplicialWalkingArrow.target K)

/-- The mate of the projection from Q-realization. -/
def send : K ⟶ Q.obj K :=
  coherentRightMappingAdjunction.homEquiv K K (coherentRightMappingProjection.app K)

theorem send_weak : simplicialGeometricWeakEquivalences (send K) := by
  apply (coherentRightMappingAdjunction_geometricWeakEquivalence_iff _).1
  rw [send, Equiv.symm_apply_apply]
  exact coherentRightMappingProjection_geometricWeakEquivalence K

def comparison : K ⟶ RM (src K) (tgt K) := send K ≫ (identify K).inv

theorem comparison_weak : simplicialGeometricWeakEquivalences (comparison K) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (send_weak K)
    (simplicialGeometricWeakEquivalences.of_isIso _)

def paths : K.HomotopyCategory ≌ (RM (src K) (tgt K)).HomotopyCategory :=
  let _ := rightMappingSpace_kanComplex (src K) (tgt K)
  fundamental _ (comparison_weak K)

def liftMapping {X : SSet.{u}} (x y : X _⦋0⦌) :
    U.obj (RM x y) ≅ rightMappingSpace (C := U.obj X) (ULift.up x) (ULift.up y) :=
  U.mapIso (rightMappingSpaceIso x y) ≪≫ liftRight x y

abbrev largeSrc : (U.obj (A K)) _⦋0⦌ := ULift.up (src K)
abbrev largeTgt : (U.obj (A K)) _⦋0⦌ := ULift.up (tgt K)

def pathsLarge :
    K.HomotopyCategory ≌ (RM (largeSrc K) (largeTgt K)).HomotopyCategory :=
  let i := SSet.hoFunctor.mapIso (liftMapping (src K) (tgt K))
  (paths K).trans ((homotopyCategoryULiftEquivalence.{u+1,u} _).symm.trans
    (CategoryTheory.Equivalence.mk i.hom.toFunctor i.inv.toFunctor
      (eqToIso (congrArg Cat.Hom.toFunctor i.hom_inv_id).symm)
      (eqToIso (congrArg Cat.Hom.toFunctor i.inv_hom_id))))

/-- For a fully faithful functor with this lifted source, the complete
fundamental groupoid of the forward mapping space survives in its image. -/
def imagePaths {B : SSet.{u+1}} [B.Quasicategory] {F : U.obj (A K) ⟶ B}
    (hf : SimplicialMap.IsFullyFaithful F) :
    K.HomotopyCategory ≌ (image F (largeSrc K) (largeTgt K)).HomotopyCategory :=
  let _ : (U.obj (A K)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (quasi K)
  (pathsLarge K).trans (onPaths hf (largeSrc K) (largeTgt K))

/-- A concrete map from the lifted Kan complex into the two image objects'
right mapping space. -/
def sendTo {B : SSet.{u+1}} (F : U.obj (A K) ⟶ B) :
    U.obj K ⟶ image F (largeSrc K) (largeTgt K) :=
  U.map (comparison K) ≫ (liftMapping (src K) (tgt K)).hom ≫
    rightMappingSpaceMap F (largeSrc K) (largeTgt K)

theorem sendTo_weak {B : SSet.{u+1}} [B.Quasicategory] {F : U.obj (A K) ⟶ B}
    (hf : SimplicialMap.IsFullyFaithful F) :
    simplicialGeometricWeakEquivalences (sendTo K F) := by
  let _ : (U.obj (A K)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (quasi K)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((simplicialGeometricWeakEquivalences_ulift_iff _).2 (comparison_weak K))
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) (weak hf _ _))

private def ofEdge {C : SmallSimplicialCategory.{u}} (a b : C)
    (d : SSet.Edge ((coherentNerveVertexEquiv C).symm a) ((coherentNerveVertexEquiv C).symm b)) :
    CoherentNerveEdge a b := by
  refine ⟨SSet.yonedaEquiv.symm d.edge, ?_, ?_⟩
  · rw [show SSet.stdSimplex.map (SimplexCategory.δ 1) = SSet.stdSimplex.δ (1 : Fin 2) from rfl,
      d.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact (coherentNerveVertexEquiv C).apply_symm_apply a
  · rw [show SSet.stdSimplex.map (SimplexCategory.δ 0) = SSet.stdSimplex.δ (0 : Fin 2) from rfl,
      d.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact (coherentNerveVertexEquiv C).apply_symm_apply b

omit [K.KanComplex] in
theorem noReverse : IsEmpty (SSet.Edge (tgt K) (src K)) := by
  constructor
  intro d
  let C := SimplicialWalkingArrow.asSCat K
  let a : C := SimplicialWalkingArrow.source K
  let b : C := SimplicialWalkingArrow.target K
  let e := ofEdge b a d
  let v : ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ := coherentNerveEdgeEquiv b a e
  exact v.property

/-- The fully faithful image has no reverse arrow either. -/
theorem noReverse_image {B : SSet.{u+1}} [B.Quasicategory] {F : U.obj (A K) ⟶ B}
    (hf : SimplicialMap.IsFullyFaithful F) :
    IsEmpty (SSet.Edge (F.app _ (largeTgt K)) (F.app _ (largeSrc K))) := by
  let _ : (U.obj (A K)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (quasi K)
  obtain ⟨r,_⟩ :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).1
      hf (largeTgt K) (largeSrc K)
  constructor
  intro d
  let v := (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm d
  let e := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
    (largeTgt K) (largeSrc K) (r.app _ v)
  exact (noReverse K).false (edgeULiftDown e)

/-! ## A group as the loop group of an arrow -/

namespace Group
variable (G : Type u) [Group G]

abbrev BG := nerve (AsSmall.{u} (SingleObj G))

def fundamentalBG : (BG G).HomotopyCategory ≌ SingleObj G :=
  let i := nerveFunctorCompHoFunctorIso.app (Cat.of (AsSmall.{u} (SingleObj G)))
  let e := CategoryTheory.Equivalence.mk i.hom.toFunctor i.inv.toFunctor
    (eqToIso (congrArg Cat.Hom.toFunctor i.hom_inv_id).symm)
    (eqToIso (congrArg Cat.Hom.toFunctor i.inv_hom_id))
  e.trans AsSmall.equiv.symm

instance kan : (BG G).KanComplex :=
  (kanComplex_iff_quasicategory_and_isGroupoid _).2
    ⟨inferInstance, isGroupoid_of_reflects_iso (fundamentalBG G).functor⟩

abbrev shape := A (BG G)
abbrev first := largeSrc (BG G)
abbrev last := largeTgt (BG G)

def atSource : SingleObj G ≌ (RM (first G) (last G)).HomotopyCategory :=
  (fundamentalBG G).symm.trans (pathsLarge (BG G))

/-- There is only one isomorphism class of forward arrows. -/
theorem connected (z w : (RM (first G) (last G)).HomotopyCategory) :
    Nonempty (z ≅ w) :=
  let e := (atSource G).symm
  ⟨e.fullyFaithfulFunctor.preimageIso (eqToIso (Subsingleton.elim _ _))⟩

def basepoint := (atSource G).functor.obj (SingleObj.star G)

/-- Multiplication on this endomorphism monoid is composition. Its
underlying category is a groupoid because it presents a Kan complex. -/
def loops : G ≃* End (basepoint G) :=
  (SingleObj.toEnd G).trans ((atSource G).fullyFaithfulFunctor.mulEquivEnd _)

variable {B : SSet.{u+1}} [B.Quasicategory] {F : U.obj (shape G) ⟶ B}
  (hf : SimplicialMap.IsFullyFaithful F)

abbrev imagePoint (F : U.obj (shape G) ⟶ B) :=
  (SSet.mapHomotopyCategory (rightMappingSpaceMap F (first G) (last G))).obj (basepoint G)

/-- Identify the loop group at the image of this specific arrow. -/
def imageLoops : G ≃* End (imagePoint G F) :=
  let _ : (U.obj (shape G)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (quasi _)
  (loops G).trans ((onPaths hf (first G) (last G)).fullyFaithfulFunctor.mulEquivEnd _)

/-- The map on loop classes is exactly the map induced by the functor. -/
theorem imageLoops_map (g : G) :
    (imageLoops G hf g).asHom =
      (SSet.mapHomotopyCategory (rightMappingSpaceMap F (first G) (last G))).map
        (loops G g).asHom := rfl

theorem nontrivial {g : G} (h : g ≠ 1) :
    (loops G g).asHom ≠ 𝟙 _ := by
  intro e
  apply h
  apply (loops G).injective
  rw [map_one]
  exact End.ext e

include hf in
theorem preserved {g : G} (h : g ≠ 1) :
    (SSet.mapHomotopyCategory (rightMappingSpaceMap F (first G) (last G))).map
      (loops G g).asHom ≠ 𝟙 _ := by
  let _ : (U.obj (shape G)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (quasi _)
  exact preserves hf _ _ (nontrivial G h)

end Group

/-! ## An order-two example in the lowest universe -/

abbrev C₂ := Equiv.Perm (Fin 2)
abbrev exampleShape := Group.shape C₂
abbrev left := Group.first C₂
abbrev right := Group.last C₂
def τ : C₂ := Equiv.swap 0 1

theorem τ_ne : τ ≠ 1 := by
  intro e
  have h := congrArg (fun p : C₂ => p 0) e
  simp [τ] at h

def generator := (Group.loops C₂ τ).asHom

theorem orderTwo : generator ≠ 𝟙 _ ∧ generator ≫ generator = 𝟙 _ := by
  refine ⟨Group.nontrivial C₂ τ_ne, ?_⟩
  change ((Group.loops C₂ τ) * (Group.loops C₂ τ)).asHom = (1 : End _).asHom
  rw [← map_mul, show τ * τ = 1 from Equiv.swap_mul_self _ _, map_one]

theorem source_loop : HasLoop (RM left right) := ⟨_,generator,orderTwo.1⟩

variable {B : SSet.{1}} [B.Quasicategory] {F : U.obj exampleShape ⟶ B}
  (hf : SimplicialMap.IsFullyFaithful F)

include hf in
theorem orderTwo_image :
    let g := (SSet.mapHomotopyCategory (rightMappingSpaceMap F left right)).map generator
    g ≠ 𝟙 _ ∧ g ≫ g = 𝟙 _ := by
  refine ⟨Group.preserved C₂ hf τ_ne, ?_⟩
  dsimp only
  rw [← CategoryTheory.Functor.map_comp, orderTwo.2, CategoryTheory.Functor.map_id]

include hf in
theorem detect : HasLoop (image F left right) :=
  ⟨_,_,(orderTwo_image hf).1⟩

end
end RSTT.HigherProbe
