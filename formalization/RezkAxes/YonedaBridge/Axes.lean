import Reedy.Left
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import LeanFormalizations.CompleteSegalSpaces.HorizontalColumnCounit
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal

/-! Compare the two axes of an object classified by a left fibration over a point. -/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open HomotopicalAlgebra LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.YonedaBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {X Y Z : BisimplicialSet.{u}}

namespace Axes
abbrev diag (X : BisimplicialSet.{u}) := bisimplicialDiagonal.obj X
abbrev objects (X : BisimplicialSet.{u}) := X.obj (op ⦋0⦌)

abbrev first (n : ℕ) := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
abbrev drop (n : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ n :=
  (SimplexCategory.isTerminalZero.from n.unop).op

theorem retract (n : ℕ) : drop (op ⦋n⦌) ≫ first n = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  exact SimplexCategory.isTerminalZero.hom_ext _ _

def augment (X : BisimplicialSet.{u}) :
    (Functor.const SimplexCategoryᵒᵖ).obj (objects X) ⟶ X where
  app n := X.map (drop n)
  naturality n m f := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp,← Functor.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

theorem horizontalFirst (h : IsReedyLeftFibration (terminal.from X)) (n : ℕ) :
    (monomorphisms SSet).rlp (X.map (first n)) := by
  let i := horizontalInitialVertex.{u} n
  let f := terminal.from X
  let T := ⊤_ BisimplicialSet.{u}
  let : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (terminalIsTerminal.isTerminalObj (horizontalWeightedLimitFunctor Δ[n]) T)
      (terminalIsTerminal.isTerminalObj (horizontalWeightedLimitFunctor Δ[0]) T) _
  let a : CategoryTheory.Arrow.mk (relativeHorizontalRestriction f i) ≅ CategoryTheory.Arrow.mk (horizontalRestriction X i) :=
    CategoryTheory.Arrow.isoMk (Iso.refl _)
      (asIso (pullback.fst (horizontalWeightedLimitMap f Δ[0]) (horizontalRestriction T i)))
      (by rw [Iso.refl_hom, Category.id_comp]; exact (relativeHorizontalRestriction_fst f i).symm)
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff
    (a ≪≫ horizontalRestrictionStdSimplexArrowIso X (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))).mp (h.2 n)


def constIso (K : SSet.{u}) :
    K ≅ diag ((Functor.const SimplexCategoryᵒᵖ).obj K) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    rfl)

def flipIso (X : BisimplicialSet.{u}) : diag (transposeSimplicialSpace X) ≅ diag X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom ((X.map f).naturality f) x)

def vertical (X : BisimplicialSet.{u}) : objects X ⟶ diag X :=
  (constIso _).hom ≫ bisimplicialDiagonal.map (augment X)

def horizontal (X : BisimplicialSet.{u}) : rowZero.obj X ⟶ diag X :=
  vertical (transposeSimplicialSpace X) ≫ (flipIso X).hom

theorem vertical_natural (f : X ⟶ Y) : vertical X ≫ bisimplicialDiagonal.map f =
    f.app (op ⦋0⦌) ≫ vertical Y := by
  apply NatTrans.ext
  funext d
  exact NatTrans.congr_app (f.naturality (drop d)) d

theorem horizontal_natural (f : X ⟶ Y) : horizontal X ≫ bisimplicialDiagonal.map f =
    rowZero.map f ≫ horizontal Y := by
  apply NatTrans.ext
  funext d
  exact (f.app d).naturality (drop d)

/-- Any object whose horizontal first-vertex evaluations lift against every monomorphism
can be compared to its diagonal from the vertical axis. -/
theorem comparison (h : ∀ n, (monomorphisms SSet).rlp (X.map (first n))) :
    simplicialGeometricWeakEquivalences (vertical X) := by
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) ?_
  let := kanQuillenModelCategory.{u}
  refine (weakEquivalence_iff (bisimplicialDiagonal.map (augment X))).mp ?_
  apply bisimplicialDiagonal_map_weakEquivalence
  rintro ⟨⟨n⟩⟩
  have e : (augment X).app (op ⦋n⦌) ≫ X.map (first n) = 𝟙 _ := by
    change X.map _ ≫ X.map _ = _
    rw [← Functor.map_comp, retract, CategoryTheory.Functor.map_id]
    rfl
  have w : trivialFibrations SSet (X.map (first n)) := by
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact h n
  apply (weakEquivalence_iff _).mpr
  apply (weakEquivalences SSet).of_postcomp _ _ ((weakEquivalence_iff _).mp ((mem_trivialFibrations_iff _).mp w).2)
  rw [e]
  exact (weakEquivalences SSet).id_mem _

theorem vertical_weak (h : IsReedyLeftFibration (terminal.from X)) :
    simplicialGeometricWeakEquivalences (vertical X) :=
  comparison (horizontalFirst h)

theorem horizontal_weak (h : IsReedyFibrant X) :
    simplicialGeometricWeakEquivalences (horizontal X) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (comparison (rlp_monomorphisms_horizontalColumn_firstVertex h)) (simplicialGeometricWeakEquivalences.of_isIso _)

end Axes

end
end RSTT.YonedaBridge
