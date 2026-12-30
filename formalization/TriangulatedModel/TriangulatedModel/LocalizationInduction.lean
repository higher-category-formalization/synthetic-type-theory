import TriangulatedModel.LocalizationPath

/-!
# Dependent elimination for simplicial reflection

Use a cofibrant unit to obtain strict computation. A section of its
comparison to the original target and the vertical contractibility
of that comparison give computation in the identity type for the
original, strictly left exact reflector. Neither argument requires
the base of the family to be fibrant.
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


open MonoidalCategory MonoidalClosed
namespace Reflect
variable {X Y E B : Cubes.{u}} (k : X ⟶ Y) (p : E ⟶ B)

abbrev replacement := MorphismProperty.factorizationData
  (cofibrations _) (trivialFibrations _) k

theorem comparison_trivial : trivialFibrations _ (replacement k).p :=
  (replacement k).hp

def split : Y ⟶ (replacement k).Z := by
  have : Cofibration (initial.to Y) := (cof_iff _).mpr inferInstance
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (comparison_trivial k)
  exact (show CommSq (initial.to _) (initial.to Y) (replacement k).p (𝟙 Y)
    from ⟨initialIsInitial.hom_ext _ _⟩).lift

theorem split_eq : split k ≫ (replacement k).p = 𝟙 Y := by
  have : Cofibration (initial.to Y) := (cof_iff _).mpr inferInstance
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (comparison_trivial k)
  exact (show CommSq (initial.to _) (initial.to Y) (replacement k).p (𝟙 Y)
    from ⟨initialIsInitial.hom_ext _ _⟩).fac_right

variable [WeakEquivalence (restrict.map k)] [Fibration p]

theorem replacement_weak : WeakEquivalence (restrict.map (replacement k).i) := by
  have := ((mem_trivialFibrations_iff _).mp (comparison_trivial k)).2
  have := restriction_weak (replacement k).p
  exact
    weakEquivalence_of_postcomp_of_fac ((restrict.map_comp _ _).symm.trans
      (congrArg restrict.map (replacement k).fac))

theorem strict (h : Local p) (P : internalHom.PullbackObjObj (replacement k).i p) :
    trivialFibrations _ P.π := by
  have := (cof_iff _).mp ((cofibration_iff _).mpr (replacement k).hi)
  have := replacement_weak k
  exact enriched _ p h P

theorem strict_lift (h : Local p) : HasLiftingProperty (replacement k).i p := by
  have := (cof_iff _).mp ((cofibration_iff _).mpr (replacement k).hi)
  have := replacement_weak k
  exact lifts _ p h

theorem eliminate (h : Local p) (a : X ⟶ E) (b : Y ⟶ B) (w : a ≫ p = k ≫ b) :
    ∃ (g : Y ⟶ E) (_ : g ≫ p = b) (e : (k ≫ g) ≫ p = a ≫ p)
      (d : X ⟶ Identity.space p (k ≫ g) a e), d ≫ Identity.over p (k ≫ g) a e = 𝟙 _ := by
  let F := replacement k
  have := strict_lift k p h
  have sq : CommSq a F.i p (F.p ≫ b) :=
    ⟨by rw [← Category.assoc,F.fac,w]⟩
  let g := split k ≫ sq.lift
  have z : g ≫ p = b := by
    unfold g
    rw [Category.assoc,sq.fac_right,← Category.assoc,split_eq,Category.id_comp]
  have e : (k ≫ g) ≫ p = a ≫ p := by rw [Category.assoc,z,w]
  refine ⟨g,z,e,?_⟩
  exact image_path p F.p (comparison_trivial k) (k ≫ split k) F.i
    (by rw [Category.assoc,split_eq,Category.comp_id,F.fac]) sq.lift b sq.fac_right
    (k ≫ g) a (Category.assoc _ _ _) sq.fac_left e

section

variable {D : Cubes.{u}} (q : D ⟶ (family p).left) [Fibration q]

omit [Fibration p] in
theorem induction (h : Local q) (a : E ⟶ D) (w : a ≫ q = (unit p).left) :
    ∃ (g : (family p).left ⟶ D) (_ : g ≫ q = 𝟙 _)
      (e : ((unit p).left ≫ g) ≫ q = a ≫ q)
      (d : E ⟶ Identity.space q ((unit p).left ≫ g) a e),
      d ≫ Identity.over q ((unit p).left ≫ g) a e = 𝟙 _ := by
  have := relative_unit_iso p
  exact eliminate (unit p).left q h a (𝟙 _) (w.trans (Category.comp_id _).symm)

end

theorem induction_absolute (q : E ⟶ L.obj X) [Fibration q] (h : Local q)
    (a : X ⟶ E) (w : a ≫ q = η.app X) :
    ∃ (g : L.obj X ⟶ E) (_ : g ≫ q = 𝟙 _)
      (e : (η.app X ≫ g) ≫ q = a ≫ q)
      (d : X ⟶ Identity.space q (η.app X ≫ g) a e),
      d ≫ Identity.over q (η.app X ≫ g) a e = 𝟙 _ := by
  have := counit X
  exact eliminate (η.app X) q h a (𝟙 _) (w.trans (Category.comp_id _).symm)

end Reflect
end RSTT.Triangulated
