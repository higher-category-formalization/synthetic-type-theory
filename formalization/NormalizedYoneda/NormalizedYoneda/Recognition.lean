import NaturalYoneda.Corepresentable

/-!
# Recognition of evaluation at the identity

Test a map of families on one point in the row at a representable.
A path in the strict fiber suffices. The conclusion is a homotopy of the
entire right mapping space maps in the strict target fiber.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer TwistedTransfer.Laws RSTT.Simplicial Corepresentation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200


section General
open SSet
variable {T E C E' C' : SSet.{u}} {p : E ⟶ C} {q : E' ⟶ C'}
  {a b c : T ⟶ E} {l : T ⊗ Δ[1] ⟶ C}

theorem push {f : E ⟶ E'} {g : C ⟶ C'} (h : f ≫ q = p ≫ g)
    (t : Motion p l a b) : Motion q (l ≫ g) (a ≫ f) (b ≫ f) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := t
  exact ⟨s ≫ f, by rw [Category.assoc,h,Category.assoc], (Category.assoc _ _ _).symm,
    (Category.assoc _ _ _).symm⟩

/-- Prefix a transport by a path over its initial vertex. -/
theorem prepend (hp : leftFibrations p)
    (u : Motion p (fst _ _ ≫ a ≫ p) a b) (v : Motion p l b c) : Motion p l a c := by
  let d := T ◁ stdSimplex.σ (0 : Fin 2) ≫ l
  have e : T ◁ stdSimplex.δ (2 : Fin 3) ≫ d = fst _ _ ≫ a ≫ p := by
    have k : ι₀ ≫ l = a ≫ p := by
      obtain ⟨w,hw,hw₀,hw₁⟩ := u
      obtain ⟨t,rfl,rfl,rfl⟩ := v
      rw [← Category.assoc, ← hw₁, Category.assoc, hw]
      simp
    unfold d
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) by
        simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]
        exact congrArg SSet.stdSimplex.map (by decide),
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← k]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    have h : T ◁ stdSimplex.σ (0 : Fin 1) =
        fst T Δ[1] ≫ CartesianMonoidalCategory.lift (𝟙 T)
          (stdSimplex.isTerminalObj₀.from T) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h, Category.assoc]
    rfl
  have i : T ◁ stdSimplex.δ (0 : Fin 3) ≫ d = l := by
    unfold d
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ by
        simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]
        exact (congrArg SSet.stdSimplex.map (show _ = 𝟙 ⦋1⦌ by decide)).trans (SSet.stdSimplex.map_id _),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have j : T ◁ stdSimplex.δ (1 : Fin 3) ≫ d = l := by
    unfold d
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ by
        simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]
        exact (congrArg SSet.stdSimplex.map (show _ = 𝟙 ⦋1⦌ by decide)).trans (SSet.stdSimplex.map_id _),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← e] at u
  rw [← i] at v
  exact j ▸ triangle hp d u v

end General

variable {A : SSet.{u}} (x : A _⦋0⦌)
  (G : SSet.uliftFunctor.{u+1,u}.obj A.op ⟶ spaces.{u})

abbrev source := printedYonedaPresheaf x
abbrev probe := cylinderFamilyPrism
  (rightMappingSpaceCylinderInclusion (fixed x) (SSet.functionSpaceVertexEquiv _ _ G))

abbrev Normalized (z : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategory onePointSpaceVertex.{u}) :=
  Motion pointedSpacesProjection (fst _ _ ≫ unitPoint x ≫ pointedSpacesProjection)
    (unitPoint x) z

theorem recognition
    {z : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategory onePointSpaceVertex.{u}}
    {f : diagramRightMappingSpace (source x) G ⟶ GrothPoint.fiber G (printedYonedaEvaluationVertex x)}
    (hz : Normalized x z)
    (hf : Motion pointedSpacesProjection (probe x G ≫ evaluation x)
      (startAt z) (f ≫ pullback.fst _ _)) :
    Nonempty (SSet.Homotopy f (GrothPoint.yoneda x G)) := by
  have h := TwistedTransfer.Laws.change (SSet.stdSimplex.isTerminalObj₀.from
    (diagramRightMappingSpace (source x) G)) hz
  simp only [whiskerRight_fst_assoc, Category.assoc] at h
  exact Corepresentation.unique leftFibrations_pointedSpacesProjection
    (prepend leftFibrations_pointedSpacesProjection h hf)
    (point_motion _ _ _ _ (GrothPoint.identityPoint_over x))


end
end RSTT.NormalizedYoneda
