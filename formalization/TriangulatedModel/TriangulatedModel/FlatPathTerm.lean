import TriangulatedModel.BoundedPaths

/-! # The small path comparison as a split function -/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory



open RSTT.LICS
namespace Context.Locked
open ModeAction Modal.Paths

variable {Γ Δ : Cubes.{u+1}} (A : Family ((lock .flat).obj Γ))
    (h : A.d.Bounded) (a b : A.Value)

abbrev flatSource := idSource .flat A (boundedFactor .flat A.d h) a b
abbrev flatTarget := boxTarget .flat A (boundedFactor .flat A.d.identity h.identity) a b
abbrev flatFunction := (flatSource A h a b).pi
  ((flatTarget A h a b).pull (flatSource A h a b).projection)

abbrev pathComparison := onPaths .flat A _ _ a b (smallAction .flat A h)

def flatBody :
    ((flatTarget A h a b).pull (flatSource A h a b).projection).Value :=
  ⟨pathComparison A h a b ≫ (flatTarget A h a b).coord,by
    change (_ ≫ _) ≫ (flatTarget A h a b).d.p =
      (flatSource A h a b).projection ≫ (flatTarget A h a b).name
    rw [Category.assoc,(flatTarget A h a b).square.w,← Category.assoc,pathComparison,
      onPaths_base]⟩

def flatPathMap : (flatFunction A h a b).Value :=
  (flatSource A h a b).lam _ (flatBody A h a b)

theorem flatPathApp (p : (flatSource A h a b).Value) :
    ((flatSource A h a b).app _ (flatPathMap A h a b) p).val =
      (applyPath .flat A _ _ a b (smallAction .flat A h) p).val := by
  rw [flatPathMap,Family.app_beta]
  dsimp only [substitute,flatBody,pathComparison,flatSource]
  rw [← Category.assoc,onPaths_graph]
  exact Family.graph_coord _ _

abbrev introSmall := introAt .flat A (boundedFactor .flat A.d h) a

theorem flatPathRefl :
    ((flatSource A h a a).app _ (flatPathMap A h a a)
      ((smallBox .flat A h).refl (introSmall A h a))).val =
      (introAt .flat (A.identity a a) (boundedFactor .flat A.d.identity h.identity)
        (A.refl a)).val := by
  rw [flatPathApp,apply_refl]

theorem flatPathWeak : WeakEquivalence (pathComparison A h a b) := onPaths_weak _ _ _ _ _ _ _

theorem flatPathProof :
    trivialFibrations _ (smallIsEquiv .flat A h a b).projection :=
  (axiom3 .flat A _ _ a b (smallAction .flat A h)).2

end Context.Locked
end RSTT.Triangulated
