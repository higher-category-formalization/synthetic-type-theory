import TriangulatedModel.Quillen
import TriangulatedModel.SmallCylinder
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import HigherToposTheory.Chapter1.RealizedKanComparison

/-!
# Small lifting problems and objectwise deformations

The tests include representables times horn inclusions. We first obtain
a fibration at every shape and construct a relative deformation over a
possibly nonfibrant base. This uses the cylinder of
LeanFormalizations.Quasicategories.CylinderMappingFiberKan.
-/

open CategoryTheory Limits MonoidalCategory Opposite
open SSet TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section

namespace RSTT.Triangulated.SmallTest
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

abbrev Tests {X Y : Cubes.{u}} (p : X ⟶ Y) : Prop :=
  ∀ ⦃A B : Cubes.{u}⦄ (i : A ⟶ B), (∀ j d, Small.{v} ((A.obj j).obj d)) →
    (∀ j d, Small.{v} ((B.obj j).obj d)) →
    trivialCofibrations Cubes i → HasLiftingProperty i p

theorem smallRepresent (P : Shape) (K : SSet.{u})
    (hK : ∀ d, Small.{v} (K.obj d)) (j : Shapeᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    Small.{v} ((((parameter (represent P)).obj K).obj j).obj d) := by
  let : Small.{v} (K.obj d) := hK d
  change Small.{v} (ULift.{u} (j.unop ⟶ P) × K.obj d)
  infer_instance

theorem pointwise {X Y : Cubes.{u}} {p : X ⟶ Y} (h : Tests.{u,v} p)
    (j : Shapeᵒᵖ) : modelCategoryQuillen.J.rlp (p.app j) := by
  intro A B f hf
  simp only [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨a⟩⟩ := hf
  have e : ∀ d, Small.{v} ((Δ[n+1] : SSet.{u}).obj d) :=
    fun d => small_of_injective (f := stdSimplex.objEquiv) (stdSimplex.objEquiv.injective)
  have k : ∀ d, Small.{v} ((Λ[n+1,a] : SSet.{u}).obj d) := by
    intro d
    have := e d
    exact small_of_injective (β := (Δ[n+1] : SSet.{u}).obj d) Subtype.val_injective
  have t : trivialCofibrations SSet.{u} (horn (n+1) a).ι :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mp
      (anodyneExtensions.horn_ι _)
  let P := j.unop
  exact ((Represent.adjunction P).hasLiftingProperty_iff _ p).mp
    (h _ (smallRepresent P _ k) (smallRepresent P _ e)
      ((parameters_quillen (represent P)).map_trivialCofibration _ t))

/-- Choices pointwise in the indexing shape. No naturality in j is required. -/
structure Motion {X Z : Cubes.{u}} (i : X ⟶ Z) where
  r (j) : Z.obj j ⟶ X.obj j
  H (j) : Z.obj j ⊗ Δ[1] ⟶ Z.obj j
  left (j) : i.app j ≫ r j = 𝟙 _
  zero (j) : ι₀ ≫ H j = r j ≫ i.app j
  one (j) : ι₁ ≫ H j = 𝟙 _
  fixed (j) : i.app j ▷ Δ[1] ≫ H j = SemiCartesianMonoidalCategory.fst _ _ ≫ i.app j

variable {X Z Y : Cubes.{u}} {i : X ⟶ Z}

def motion (p : X ⟶ Y) (q : Z ⟶ Y)
    (hi : trivialCofibrations Cubes i) (hp : Tests.{u,v} p) (hq : fibrations Cubes q)
    (w : i ≫ q = p) : Motion i := by
  have hq' : Tests.{u,0} q :=
    fun _ _ _ _ _ t => MorphismProperty.hasLiftingProperty_of_wfs _ _ t hq
  have h : ∀ j, anodyneExtensions (i.app j) := by
    change cofibrations Cubes i ∧ weakEquivalences Cubes i at hi
    rw [(classes _).cof,(classes _).weak] at hi
    intro j
    exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mpr
      ⟨hi.1 j,hi.2 j⟩
  choose r H l e₀ e₁ rel using fun j =>
    deformation _ _ _ (h j) (pointwise hp j) (pointwise hq' j) (NatTrans.congr_app w j)
  exact ⟨r,H,l,e₀,e₁,rel⟩

end RSTT.Triangulated.SmallTest
