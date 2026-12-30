import CoherentYoneda.Pair.Fiber
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Evaluation in two models of covariant representables

A common bisimplicial fiber compares the actual two evaluations. Both legs
from the mapping objects to its diagonal are geometric weak equivalences.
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

open LeanFormalizations.Quasicategories
open RSTT.Simplicial.Split.Representable

def invert {S T : SSet.{u}} (f : S ⟶ T) (h : simplicialGeometricWeakEquivalences f) :
    toKanHomotopyCategory.obj S ≅ toKanHomotopyCategory.obj T :=
  let : IsIso (toKanHomotopyCategory.map f) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).mp h
  asIso (toKanHomotopyCategory.map f)

theorem invert_hom {S T : SSet.{u}} (f : S ⟶ T) (h : simplicialGeometricWeakEquivalences f) :
    (invert f h).hom = toKanHomotopyCategory.map f := rfl

theorem geometric_of_rlp {S T : SSet.{u}} {f : S ⟶ T}
    (h : (monomorphisms SSet).rlp f) : simplicialGeometricWeakEquivalences f :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h)

namespace Pair
variable (a b : Vertex X)
abbrev sections := representableLeftMapSpace (C := Q X) (source b) (source a)
abbrev rowEval := representableLeftMapEvaluation (C := Q X) (source b) (source a)

abbrev cssLeg := evaluation a b ≫ fromOrdered a b
abbrev rowLeg := rowEval a b ≫ fromLeft a b

variable (hx : IsCompleteSegalSpaceSpec X)
include hx

theorem css_weak : simplicialGeometricWeakEquivalences (cssLeg a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (geometric_of_rlp (trivial a b hx))
    (fromOrdered_weak a b hx.1)

theorem row_weak : simplicialGeometricWeakEquivalences (rowLeg a b) := by
  let : (Q X).Quasicategory := row_category hx
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (geometric_of_rlp (rlp_monomorphisms_representableLeftMapEvaluation _ _))
    (fromLeft_weak a b hx.1)

def edgeComparison : toKanHomotopyCategory.obj (edges a b) ≅
    toKanHomotopyCategory.obj (leftMappingSpace (X := Q X) (source b) (source a)) :=
  invert _ (fromOrdered_weak a b hx.1) ≪≫ (invert _ (fromLeft_weak a b hx.1)).symm

def sectionComparison : toKanHomotopyCategory.obj (maps a b) ≅
    toKanHomotopyCategory.obj (sections a b) :=
  invert _ (css_weak a b hx) ≪≫ (invert _ (row_weak a b hx)).symm

/-- The comparison of sections intertwines the two evaluations. -/
theorem evaluates :
    (sectionComparison a b hx).hom ≫ toKanHomotopyCategory.map (rowEval a b) =
      toKanHomotopyCategory.map (evaluation a b) ≫ (edgeComparison a b hx).hom := by
  apply (cancel_mono (invert _ (fromLeft_weak a b hx.1)).hom).mp
  simp only [sectionComparison,edgeComparison,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  rw [invert_hom (fromLeft a b), ← Functor.map_comp (f := rowEval a b)]
  change _ ≫ (invert _ (row_weak a b hx)).inv ≫ (invert _ (row_weak a b hx)).hom = _
  rw [Iso.inv_hom_id,Category.comp_id,invert_hom,invert_hom,← Functor.map_comp]
  rfl

end Pair
end
end RSTT.YonedaBridge
