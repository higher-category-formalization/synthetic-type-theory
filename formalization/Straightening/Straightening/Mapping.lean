import Straightening.Small
import HigherToposTheory.Chapter3.SharpSliceSimplicialModel
import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import HigherToposTheory.Chapter1.RealizedKanComparison

/-!
# Mapping spaces of classified projections

Conjugation by the chosen comparisons is an actual simplicial
map. The degrees higher than zero retain families of marked maps.
The inverse at the source and the forward map at the target are
the same maps as in the marked round trip.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening

open Construction Diagram

open CategoryTheory.MonoidalCategory HomotopicalAlgebra MarkedSSet

section Slice

attribute [local instance] kanQuillenModelCategory sharpSliceOrdinaryEnrichment

variable {B : SSet.{u}}

/-- The structure map and the natural marking determine the same slice
object, including its map to the sharp base. -/
theorem eq_natural {X : MarkedSSetOver B} (hX : IsCartesianFibrant X) :
    ∃ (Y : SSet.{u}) (p : Y ⟶ B) (hp : IsCartesianFibration p),
      X = MarkedSSetOver.mk (natural p hp) p := by
  obtain ⟨hp, hm⟩ := hX.exists_eq_natural
  refine ⟨_, X.hom.hom, hp, CostructuredArrow.obj_ext (S := 𝟭 MarkedSSet.{u})
    (T := sharp.obj B) X (MarkedSSetOver.mk (natural X.hom.hom hp) X.hom.hom) hm ?_⟩
  apply MarkedSSet.hom_ext
  have h : (eqToHom hm).hom = 𝟙 X.left.obj := by
    change MarkedSSet.forget.map (eqToHom hm) = _
    rw [eqToHom_map]
    rfl
  change (eqToHom hm).hom ≫ X.hom.hom = X.hom.hom
  exact (congrArg (· ≫ X.hom.hom) h).trans (Category.id_comp _)

/-- A section of a Cartesian equivalence between fibrant objects is a
strong inverse, with the given section as the reverse map. -/
theorem strong_retraction {X Y : MarkedSSetOver B}
    (hX : IsCartesianFibrant X) (hY : IsCartesianFibrant Y)
    {f : X ⟶ Y} {s : Y ⟶ X} (hf : IsCartesianEquivalence f) (hs : s ≫ f = 𝟙 _) :
    StronglyHomotopic (f ≫ s) (𝟙 _) := by
  obtain ⟨A, p, hp, rfl⟩ := eq_natural hX
  obtain ⟨C, q, hq, rfl⟩ := eq_natural hY
  let P := MarkedSSetOver.mk (natural p hp) p
  let Q := MarkedSSetOver.mk (natural q hq) q
  let := quasicategory_flatMapOver_natural P hp
  let := quasicategory_flatMapOver_natural Q hq
  obtain ⟨r, hr, _⟩ := exists_strongInverse_of_isCartesianEquivalence hp hq hf
  refine stronglyHomotopic_right_of_successive_leftInverses ?_ hr
  rw [hs]
  exact (stronglyHomotopic_iff_isomorphic_vertices _ _).mpr ⟨Iso.refl _⟩

theorem slice_fibrant [ModelCategory (MarkedSSetOver B)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver B) = cofibrationsOver B)
    (hW : weakEquivalences (MarkedSSetOver B) = cartesianEquivalences B)
    {X : MarkedSSetOver B} (hX : IsCartesianFibrant X) : IsFibrant X := by
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp, trivialCofibrations, hC, hW]
  intro A C i hi
  refine ⟨fun {a b} _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hX i hi.1 hi.2 a
  exact ⟨⟨g, hg, terminal.hom_ext _ _⟩⟩

/-- The target variable on the Kan mapping space. -/
theorem postcomp (A : MarkedSSetOver B) {X Y : MarkedSSetOver B}
    (hx : IsCartesianFibrant X) (hy : IsCartesianFibrant Y)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    simplicialGeometricWeakEquivalences (MarkedSSet.sharpMapOverPostcomp A f) := by
  obtain ⟨M, _, hC, hW, _⟩ := exists_cartesianModelCategory B
  let := M
  let T := sharpSliceEnrichedModelTensors B hC hW
  let : IsCofibrant A := isCofibrant_markedSSetOver B hC A
  let : IsFibrant X := slice_fibrant hC hW hx
  let : IsFibrant Y := slice_fibrant hC hW hy
  let : WeakEquivalence f := (weakEquivalence_iff _).mpr (by rw [hW]; exact hf)
  -- The two adjunctions share their tensor. Use the right adjoint
  -- whose map is definitionally postcomposition on sharp mapping spaces.
  have t := T.tensorHomQuillen A
  have q : IsQuillenAdjunction (sharpTensorParameterAdjunction A) :=
    ⟨t.map_cofibration, t.map_trivialCofibration⟩
  exact (weakEquivalence_iff _).mp (q.map_fibrant_weakEquivalence f)

private theorem precomp_family {X Y Z : MarkedSSetOver B} (i : X ⟶ Y)
    {K : SSet.{u}} (a : K ⟶ (sharpMapOver Y Z : SSet.{u})) :
    (sharpMapOverEquiv K X Z (a ≫ sharpMapOverPrecomp i Z)).1 =
      sharp.obj K ◁ i.left ≫ (sharpMapOverEquiv K Y Z a).1 := by
  have h := congrArg Over.Hom.left (sharpTensorHomEquiv_comp_precomp K i Z a)
  rw [sharpTensorHomEquiv_left, Over.comp_left, sharpTensorHomEquiv_left] at h
  exact h

end Slice

namespace Comparison

variable {B X Y : SSet.{u+1}} {p : X ⟶ B} {q : Y ⟶ B}
    {F G : B ⟶ catInfinity.{u}} (c : Comparison p F) (d : Comparison q G)

/-- Map a family of marked maps over Bᵒᵖ to a family between the
Grothendieck constructions. -/
def mapping : (sharpMapOver (source p c.fib) (source q d.fib) : SSet.{u+1}) ⟶
    (sharpMapOver (marked (code F)) (marked (code G)) : SSet.{u+1}) :=
  sharpMapOverPrecomp c.fromDiagram _ ≫ MarkedSSet.sharpMapOverPostcomp _ d.toDiagram

theorem mapping_family {T : SSet.{u+1}}
    (a : T ⟶ (sharpMapOver (source p c.fib) (source q d.fib) : SSet.{u+1})) :
    (sharpMapOverEquiv T _ _ (a ≫ c.mapping d)).1 =
      sharp.obj T ◁ c.fromDiagram.left ≫ (sharpMapOverEquiv T _ _ a).1 ≫ d.toDiagram.left := by
  rw [mapping, ← Category.assoc, sharpMapOverEquiv_comp_postcomp, precomp_family,
    Category.assoc]

theorem mapping_weak : simplicialGeometricWeakEquivalences (c.mapping d) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).mp c.backward
        (opFunctor.map q) d.fib))
    (postcomp _ (isCartesianFibrant_natural _ d.fib)
      (isCartesianFibrant_natural _ (cartesian (code G))) d.toDiagram d.forward)

end Comparison

end RSTT.Grothendieck.Straightening
