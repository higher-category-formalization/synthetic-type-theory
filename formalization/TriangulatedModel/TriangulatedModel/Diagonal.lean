import TriangulatedModel.IsEquiv

/-!
# Path induction for a family on pairs

A term at the diagonal gives a term at every path by path induction.
If the second projection from the family is a weak equivalence, the
induced comparison has an internal equivalence witness in every context.
-/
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

namespace Diagonal

variable {X D Z : Cubes.{u}}
abbrev paths (X : Cubes.{u}) := Identity.Path (terminal.from X)

def flatten (X : Cubes.{u}) : pullback (terminal.from X) (terminal.from X) ≅ X ⨯ X :=
  (IsPullback.of_hasBinaryProduct' X X).isoPullback.symm

abbrev endpoints (X : Cubes.{u}) : paths X ⟶ X ⨯ X :=
  Identity.eval _ ≫ (flatten X).hom

theorem fibrant [IsFibrant X] : Fibration (endpoints X) := by
  have : Fibration (terminal.from X) := (isFibrant_iff _).mp inferInstance
  have : Fibration (Identity.eval (terminal.from X)) := Identity.fibration _ _ _ _
  unfold endpoints
  infer_instance

abbrev refl (X : Cubes.{u}) : X ⟶ paths X := Identity.refl _

theorem refl_endpoints (X : Cubes.{u}) :
    refl X ≫ endpoints X = prod.lift (𝟙 X) (𝟙 X) := by
  rw [endpoints, refl, ← Category.assoc, Identity.refl_over, flatten, Iso.symm_hom]
  apply prod.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_inv_fst, prod.lift_fst]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, IsPullback.isoPullback_inv_snd, prod.lift_snd]
    exact pullback.lift_snd _ _ _

variable (d : D ⟶ X ⨯ X) (e : X ⟶ D)
    (w : e ≫ d = prod.lift (𝟙 X) (𝟙 X))

def J [IsFibrant X] [Fibration d] (w : e ≫ d = prod.lift (𝟙 X) (𝟙 X)) :
    Over.mk (endpoints X) ⟶ Over.mk d := by
  have : Fibration (terminal.from X) := (isFibrant_iff _).mp inferInstance
  have : HasLiftingProperty (refl X) d :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _
      (Identity.refl_trivial _) (mem_fibrations _)
  let s : CommSq e (refl X) d (endpoints X) := ⟨w.trans (refl_endpoints X).symm⟩
  exact Over.homMk s.lift s.fac_right

variable [IsFibrant X] [Fibration d]

theorem beta (w : e ≫ d = prod.lift (𝟙 X) (𝟙 X)) :
    refl X ≫ (J d e w).left = e := by
  have : Fibration (terminal.from X) := (isFibrant_iff _).mp inferInstance
  have : HasLiftingProperty (refl X) d :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _
      (Identity.refl_trivial _) (mem_fibrations _)
  let s : CommSq e (refl X) d (endpoints X) := ⟨w.trans (refl_endpoints X).symm⟩
  exact s.fac_left

theorem weak (w : e ≫ d = prod.lift (𝟙 X) (𝟙 X)) [WeakEquivalence (d ≫ prod.snd)] :
    WeakEquivalence (J d e w).left := by
  have : Fibration (terminal.from X) := (isFibrant_iff _).mp inferInstance
  have : WeakEquivalence (refl X) :=
    (weakEquivalence_iff _).mpr (Identity.refl_trivial _).2
  have : WeakEquivalence e :=
    weakEquivalence_of_postcomp_of_fac
      (show e ≫ d ≫ prod.snd = 𝟙 X by rw [← Category.assoc, w, prod.lift_snd])
  exact weakEquivalence_of_precomp_of_fac (beta d e w)

end Diagonal
end RSTT.Triangulated
