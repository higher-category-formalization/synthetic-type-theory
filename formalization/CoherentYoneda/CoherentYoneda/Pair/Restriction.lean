import CoherentYoneda.Pair.Evaluation

/-!
# Compatibility of the section comparison with literal restriction

For each bisimplicial map of representables over X its vertical and
horizontal avatars agree strictly in the common diagonal after evaluation.
This test is independent of the choice of inverse to either evaluation.
-/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open HomotopicalAlgebra LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.YonedaBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {X Y Z : BisimplicialSet.{u}}

open RSTT.Simplicial.Split RSTT.Simplicial.Split.Representable
open VerticalSlice LeanFormalizations.Quasicategories ReedySliceRestriction
open CartesianMonoidalCategory

namespace Pair

theorem points (f : vertexObject.{u} ⟶ X) :
    verticalPoint f ≫ Axes.vertical X = rowZero.map f ≫ Axes.horizontal X := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,point_column,point_row]
  let t := op ⦋0⦌
  have he : Axes.drop t = 𝟙 t :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  change (X.map (Axes.drop t)).app t _ = (X.obj t).map (Axes.drop t) _
  rw [he,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

variable (a b : Vertex X)
abbrev under (a : Vertex X) :=
  joinExtensionsProjection (SSet.const (source a) : (Δ[0] : SSet.{u}) ⟶ Q X)

variable (F : R a ⟶ R b) (hF : F ≫ rep b = rep a)

/-- A map over the base as a point of the vertical section object. -/
def cssPoint : (Δ[0] : SSet.{u}) ⟶ maps a b :=
  (verticalSliceMappingSpaceHomEquiv (rep b) (rep a) Δ[0]).symm
    ⟨fst _ _ ≫ F, by rw [Category.assoc,hF]⟩

/-- The literal restriction of a map to row zero. -/
def rowPoint : (Δ[0] : SSet.{u}) ⟶ sections a b :=
  (sectionSpaceHomEquiv (under b) (under a) Δ[0]).symm
    ⟨fst _ _ ≫ (rowIso a).inv ≫ rowZero.map F ≫ (rowIso b).hom, by
      rw [Category.assoc,Category.assoc,Category.assoc,row_proj,← Functor.map_comp,hF,
        ← row_proj,Iso.inv_hom_id_assoc]⟩

def onIdentity : vertexObject.{u} ⟶ M a b :=
  pullback.lift (covariantRepresentableIdentityMap X a ≫ F) (𝟙 _)
    (by rw [Category.assoc,hF,Category.id_comp])

theorem cssPoint_eval :
    cssPoint a b F hF ≫ covariantYonedaEvaluation (rep b) a =
      verticalPoint (onIdentity a b F hF) ≫ (verticalFiber a b).hom := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc,Category.assoc,Representable.read]
  have he : (verticalFiber a b).hom ≫ Representable.proj a (rep b) =
      (pullback.fst (rep b) (pt a)).app (op ⦋0⦌) := by
    simp only [verticalFiber,Representable.proj,Iso.trans_hom,asIso_hom,Category.assoc,pullback.map,pullback.lift_fst,
      Category.comp_id,IsPullback.isoPullback_hom_fst]
    rfl
  rw [he,verticalPoint_comp,onIdentity,pullback.lift_fst]
  unfold family cssPoint
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [constantPair,lift_fst_assoc,Category.assoc,in_base,verticalPoint]
  exact congrArg (· ≫ (covariantRepresentableIdentityMap X a ≫ F).app (op ⦋0⦌))
    ((SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _)

theorem rowPoint_eval :
    rowPoint a b F hF ≫ rowEval a b =
      rowZero.map (onIdentity a b F hF) ≫ (leftFiber a b).hom := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let p := pullback.fst (under b) (SSet.const (source a) : (Δ[0] : SSet.{u}) ⟶ Q X)
  have he : (leftFiber a b).hom ≫ p =
      rowZero.map (pullback.fst (rep b) (pt a)) ≫ (rowIso b).hom := by
    simp only [leftFiber,p,under,Iso.trans_hom,asIso_hom,Category.assoc,pullback.map,pullback.lift_fst,
      IsPullback.isoPullback_hom_fst_assoc]
  change (_ ≫ pointUndercategorySectionEvaluation (under b) (source a)) ≫ p = _ ≫ p
  rw [Category.assoc,Category.assoc,he,← Functor.map_comp_assoc,onIdentity,pullback.lift_fst,
    Functor.map_comp]
  unfold p
  rw [pointUndercategorySectionEvaluation_fst_eq_family,rowPoint,Equiv.apply_symm_apply]
  dsimp only
  have idrow : rowZero.map (covariantRepresentableIdentityMap X a) ≫ (rowIso a).hom =
      (SSet.const (pointUndercategoryIdentity (source a)) : (Δ[0] : SSet.{u}) ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,point_row,covariantRepresentableIdentityMap,
      Equiv.apply_symm_apply,row_unit,SSet.yonedaEquiv_const]
  rw [whiskerRight_fst_assoc,lift_fst_assoc,← Category.assoc,SSet.comp_const,← idrow,
    Category.assoc,Iso.hom_inv_id_assoc,Category.assoc]

private theorem throughAxes {D A B C E T E' T' P : SSet.{u}}
    (f : D ⟶ T) (g : D ⟶ T') (u : T ⟶ E) (v : T' ⟶ E')
    (a : A ⟶ P) (b : B ⟶ P) (i : A ≅ E) (j : B ≅ E') (k : E ≅ C)
    (x : D ⟶ A) (y : D ⟶ B)
    (hu : f ≫ u = x ≫ i.hom) (hv : g ≫ v = y ≫ j.hom) (h : x ≫ a = y ≫ b) :
    f ≫ (u ≫ k.hom) ≫ (i ≪≫ k).inv ≫ a = g ≫ v ≫ j.inv ≫ b := by
  rw [Iso.trans_inv,Category.assoc u,Category.assoc k.inv,Iso.hom_inv_id_assoc,
    ← Category.assoc f,hu,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc g,hv,Category.assoc,Iso.hom_inv_id_assoc,h]

/-- The comparison for strict maps already commutes before Kan localization. -/
theorem pointwise :
    cssPoint a b F hF ≫ cssLeg a b = rowPoint a b F hF ≫ rowLeg a b := by
  exact throughAxes _ _ _ _ _ _ _ _ (Representable.compare a b) _ _
    (cssPoint_eval a b F hF) (rowPoint_eval a b F hF) (points (onIdentity a b F hF))

/-- In particular, the localized comparison sends a map to its zero-row restriction. -/
theorem restricts (hx : IsCompleteSegalSpaceSpec X) :
    toKanHomotopyCategory.map (cssPoint a b F hF) ≫ (sectionComparison a b hx).hom =
      toKanHomotopyCategory.map (rowPoint a b F hF) := by
  apply (cancel_mono (invert _ (row_weak a b hx)).hom).mp
  rw [Category.assoc,sectionComparison,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  exact (toKanHomotopyCategory.map_comp _ _).symm.trans
    ((congrArg toKanHomotopyCategory.map (pointwise a b F hF)).trans
      (toKanHomotopyCategory.map_comp _ _))

/-- The terminal vertical parameter obtained by transposing the terminal point. -/
def parameterTerminal : IsTerminal (verticalParameter (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun A => horizontalColumnFunctors.flip.map
      (vertexObjectIsTerminal.from (transposeSimplicialSpace A)))
    (fun _ f => congrArg horizontalColumnFunctors.flip.map
      (vertexObjectIsTerminal.hom_ext (horizontalColumnFunctors.flip.map f) _))

def forgetParameter (A : BisimplicialSet.{u}) :
    A ⊗ verticalParameter (Δ[0] : SSet.{u}) ≅ A where
  hom := fst _ _
  inv := CartesianMonoidalCategory.lift (𝟙 _) (parameterTerminal.from _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact parameterTerminal.hom_ext _ _
  inv_hom_id := by simp

def strictMap (s : (Δ[0] : SSet.{u}) ⟶ maps a b) : R a ⟶ R b :=
  (forgetParameter (R a)).inv ≫ family (rep b) (rep a) s

theorem strictMap_over (s : (Δ[0] : SSet.{u}) ⟶ maps a b) :
    strictMap a b s ≫ rep b = rep a := by
  rw [strictMap,Category.assoc,family_comp]
  exact (forgetParameter (R a)).inv_hom_id_assoc _

theorem strictMap_point (s : (Δ[0] : SSet.{u}) ⟶ maps a b) :
    cssPoint a b (strictMap a b s) (strictMap_over a b s) = s := by
  apply ReedySliceRestriction.hom_ext
  unfold family cssPoint
  rw [Equiv.apply_symm_apply]
  exact (forgetParameter (R a)).hom_inv_id_assoc _

/-- Literal restriction of each vertex, without choosing any inverse to evaluation. -/
def restrictVertex (s : (Δ[0] : SSet.{u}) ⟶ maps a b) : Δ[0] ⟶ sections a b :=
  rowPoint a b (strictMap a b s) (strictMap_over a b s)

theorem restrict_all (hx : IsCompleteSegalSpaceSpec X) (s : (Δ[0] : SSet.{u}) ⟶ maps a b) :
    toKanHomotopyCategory.map s ≫ (sectionComparison a b hx).hom =
      toKanHomotopyCategory.map (restrictVertex a b s) := by
  have h := restricts a b (strictMap a b s) (strictMap_over a b s) hx
  rw [strictMap_point] at h
  exact h

end Pair
end
end RSTT.YonedaBridge
