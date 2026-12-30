module

public import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import all HigherToposTheory.Chapter5.PrintedYonedaSections
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

/-! Isolate the three general lemmas from the implementation of the HCFP prism.
No full faithfulness or evaluation theorem for Yoneda is used. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
universe u
namespace RSTT.Simplicial.DiagramTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false

public theorem prism_over {B E C : SSet.{u}} (p : E ⟶ C) (F G : B ⟶ C) (h : leftFibrations p) :
    diagramRightMappingPrismLift p F G h ≫ (ihom _).map p =
      cylinderFamilyPrism (rightMappingSpaceCylinderInclusion (B.functionSpaceVertexEquiv C F)
        (B.functionSpaceVertexEquiv C G)) ≫ (MonoidalClosed.pre (pullback.snd p F)).app C :=
  diagramRightMappingPrismLift_projection _ _ _ _

public theorem cylinder_weak {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory]
    {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌} (f : X ⟶ Y) (h : categoricalEquivalences f)
    (a : f.app _ x = x') (b : f.app _ y = y') :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x y ≫
      eqToHom (by rw [a,b]) ≫ rightMappingSpaceCylinderInclusion x' y') := by
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (geometric_rightMap_of_categorical f h x y)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion _ _)))

private theorem end_homotopy {T E C : SSet.{u}} {p : E ⟶ C} (hp : leftFibrations p)
    {z : C _⦋0⦌} {l m : T ⊗ Δ[1] ⟶ E}
    {d : (Δ[0] : SSet.{u}) ⟶ C} (hd : d = SSet.const z)
    {f g : T ⟶ pullback p d}
    (e : l ≫ p = m ≫ p) (h : SSet.ι₀ ≫ l = SSet.ι₀ ≫ m)
    (a : f ≫ pullback.fst p d = SSet.ι₁ ≫ l)
    (b : g ≫ pullback.fst p d = SSet.ι₁ ≫ m) : Nonempty (SSet.Homotopy f g) := by
  subst d
  have k : SSet.ι₁ ≫ m ≫ p = SSet.const z := by
    rw [← Category.assoc,← b,Category.assoc,pullback.condition,SSet.comp_const,SSet.comp_const]
  have H := prismFiberEndpoint_homotopic hp e rfl h k
  have he (a : T ⊗ Δ[1] ⟶ E) (ha : SSet.ι₁ ≫ a ≫ p = SSet.const z)
      (t : T ⟶ pullback p (SSet.const (X := Δ[0]) z))
      (ht : t ≫ pullback.fst _ _ = SSet.ι₁ ≫ a) : prismFiberEndpoint a ha = t := by
    apply pullback.hom_ext
    · rw [ht,prismFiberEndpoint,pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rwa [he _ _ _ a,he _ _ _ b] at H

public theorem same_action {T E C D : SSet.{u}} {p : E ⟶ C} (hp : leftFibrations p)
    {r : D ⟶ C} {f g : T ⟶ sectionSpace p r}
    {l m : (D ⊗ T) ⊗ Δ[1] ⟶ E}
    (e : l ≫ p = m ≫ p) (h : SSet.ι₀ ≫ l = SSet.ι₀ ≫ m)
    (a : (sectionSpaceHomEquiv p r T f).val = SSet.ι₁ ≫ l)
    (b : (sectionSpaceHomEquiv p r T g).val = SSet.ι₁ ≫ m) :
    Nonempty (SSet.Homotopy f g) := by
  let path (k : (D ⊗ T) ⊗ Δ[1] ⟶ E) := curry ((α_ D T Δ[1]).inv ≫ k)
  apply end_homotopy (leftFibrations_ihom_map D hp)
    (z := D.functionSpaceVertexEquiv C r) (l := path l) (m := path m)
    (by rw [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero])
  · apply uncurry_injective
    rw [uncurry_natural_right,uncurry_natural_right]
    unfold path
    rw [uncurry_curry,uncurry_curry,Category.assoc,Category.assoc,e]
  · apply uncurry_injective
    unfold path
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_curry]
    exact h
  · apply uncurry_injective
    unfold path
    rw [uncurry_natural_left SSet.ι₁,uncurry_curry]
    exact a
  · apply uncurry_injective
    unfold path
    rw [uncurry_natural_left SSet.ι₁,uncurry_curry]
    exact b

end
end RSTT.Simplicial.DiagramTransport
