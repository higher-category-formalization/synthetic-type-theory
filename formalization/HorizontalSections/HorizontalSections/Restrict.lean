import HorizontalSections.Reflect
import DiagramTransport.Box

/-! Restriction along the row counit and descent of a vertical calculation. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.HorizontalSections
open YonedaBridge
open ReedySliceRestriction
open CartesianMonoidalCategory MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open Simplicial.SpaceBridge
open Simplicial.DiagramTransport (counitBox ε)
variable {P R Y X E : BisimplicialSet.{u}}

theorem counit {q : E ⟶ X} (h : IsReedyFibrant P) (hp : IsReedyLeftFibration q)
    (hx : IsSegalSpace X) (r : P ⟶ X) :
    (monomorphisms SSet).rlp (restriction (ε P) q r) := by
  intro A B j hj
  have : Mono j := hj
  have : Mono (parameterMap j) := mono_parameterMap j
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet)
    (ε P) (parameterMap j)
  exact hasLiftingProperty_restriction _ _ _ j s (counitBox h hp hx s)

theorem restrict_comp (i : P ⟶ R) (k : R ⟶ Y) (p : E ⟶ X) (r : Y ⟶ X) :
    restriction (i ≫ k) p r = restriction k p r ≫ restriction i p (k ≫ r) := by
  apply ReedySliceRestriction.hom_ext p ((i ≫ k) ≫ r)
  have e (A : BisimplicialSet.{u}) (l : A ⟶ Y) :
      family _ _ (restriction l p r) = l ▷ _ ≫ family p r (𝟙 _) := by
    simpa only [Category.id_comp] using family_restriction l p r (𝟙 _)
  rw [e,comp_whiskerRight,Category.assoc,← e]
  exact (family_restriction i p (k ≫ r) (restriction k p r)).symm

theorem descend {q : E ⟶ X} (hp : IsReedyLeftFibration q) (hx : IsSegalSpace X)
    (hr : IsReedyFibrant R) (hP : IsReedyFibrant P) (i : P ⟶ R) (r : R ⟶ X)
    (h : W (restriction i q r)) :
    W (restriction (V.map (rowZero.map i)) q (ε R ≫ r)) := by
  let w := simplicialGeometricWeakEquivalences.{u}
  apply w.of_precomp (restriction (ε R) q r) _ (geometric_of_rlp (counit hr hp hx r))
  have e : V.map (rowZero.map i) ≫ ε R = ε P ≫ i :=
    verticallyDiscreteAdjRowZero.counit.naturality i
  have d : W (restriction (ε P ≫ i) q r) := by
    rw [restrict_comp]
    exact w.comp_mem _ _ h (geometric_of_rlp (counit hP hp hx _))
  have c : W (restriction (V.map (rowZero.map i) ≫ ε R) q r) := by rw [e]; exact d
  rwa [restrict_comp] at c

variable {A B : SSet.{u}}
theorem horizontal {p : A ⟶ B} (hp : leftFibrations p)
    (hn : IsReedyLeftFibration (N.map p)) (hb : IsSegalSpace (N.obj B))
    (hr : IsReedyFibrant R) (hP : IsReedyFibrant P) (i : P ⟶ R) (r : R ⟶ N.obj B)
    (h : W (restriction i (N.map p) r)) :
    W (sectionSpaceRestriction (rowZero.map i) p (rowZero.map r ≫ coherentNerveCompRowZeroIso.hom.app B)) := by
  have hu := sections hp (ε R ≫ r) (rowZero.map i) (descend hn hb hr hP i r h)
  have k : rowZero.map (ε R) = 𝟙 (rowZero.obj R) := by
    have e := verticallyDiscreteAdjRowZero.right_triangle_components R
    have u : verticallyDiscreteAdjRowZero.unit.app (rowZero.obj R) = 𝟙 (rowZero.obj R) := by
      ext m x
      rfl
    rw [u] at e
    exact e
  rw [row,Functor.map_comp,k] at hu
  exact hu

end
end RSTT.HorizontalSections
