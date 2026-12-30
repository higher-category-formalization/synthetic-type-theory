import TriangulatedModel.LocalizationInduction

/-!
# The left Bousfield localization of the cubical model

Keep the injective cofibrations and detect weak equivalences on
simplicial shapes. To factor a map, first apply injective replacement,
then relative reflection, then replace the relative reflection unit
by a cofibration. The localized trivial fibrations are exactly the
original trivial fibrations.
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

namespace Model
open MorphismProperty

abbrev weak : MorphismProperty Cubes.{u} :=
  (weakEquivalences Simplices.{u}).inverseImage restrict
abbrev cofs := cofibrations Cubes.{u}
abbrev acyclic := cofs.{u} ⊓ weak
abbrev fib := acyclic.{u}.rlp

theorem weak_iff : weak k ↔ WeakEquivalence (restrict.map k) :=
  (weakEquivalence_iff _).symm

theorem fib_iff : fib p ↔ LocalFibration p := by
  constructor
  · intro h A D i m w
    exact h i ⟨(cofibration_iff _).mp ((cof_iff _).mpr m),(weak_iff _).mpr w⟩
  · intro h A D i w
    have := (cof_iff _).mp ((cofibration_iff _).mpr w.1)
    have := (weak_iff _).mp w.2
    exact h i

theorem factor : HasFactorization acyclic.{u} fib := by
  constructor
  intro A D f
  let F := factorizationData (trivialCofibrations _) (fibrations _) f
  have := (fibration_iff _).mpr F.hp
  have := ((mem_trivialCofibrations_iff _).mp F.hi).2
  have := relative_unit_iso F.p
  have := restriction_weak F.i
  let t := F.i ≫ (unit F.p).left
  have : WeakEquivalence (restrict.map t) := by
    unfold t
    rw [Functor.map_comp]
    infer_instance
  let Q := replacement t
  have := replacement_weak t
  have := relative F.p
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp Q.hp
  let m := Q.p ≫ (family F.p).hom
  have l : Local m := by
    apply (Simplicial.Relative.criterion m).mp
    intro U V i a b c h
    exact Simplicial.Relative.transfer i (show Q.p ≫ (family F.p).hom = m from rfl)
      (Simplicial.Relative.image F.p i b c h)
  refine ⟨⟨Q.Z,Q.i,m,?_,⟨Q.hi,(weak_iff _).mpr inferInstance⟩,
    (fib_iff m).mpr ((localized m).mpr ⟨inferInstance,l⟩)⟩⟩
  unfold m
  rw [← Category.assoc,Q.fac]
  unfold t
  rw [Category.assoc,unit_first,F.fac]

theorem unchanged : fib.{u} ⊓ weak = trivialFibrations Cubes.{u} := by
  ext A D f
  constructor
  · rintro ⟨h,w⟩
    obtain ⟨hf,l⟩ := (localized f).mp ((fib_iff f).mp h)
    have := Chain.restrict_fib f
    have := (weak_iff f).mp w
    have t : trivialFibrations _ (L.map f) := by
      rw [← cofibrations_rlp]
      intro U V i hi
      exact (inclusion.hasLiftingProperty_iff i (restrict.map f)).mp
        (hasLiftingProperty_of_wfs _ _ (inclusion_quillen.map_cofibration i hi)
          (mem_trivialFibrations _))
    have := ((mem_trivialFibrations_iff _).mp
      ((trivialFibrations _).of_isPullback (square f) t)).2
    have : WeakEquivalence (unit f).left := l
    exact (mem_trivialFibrations_iff _).mpr ⟨hf,
      by rw [← unit_first f]; infer_instance⟩
  · intro h
    have := ((mem_trivialFibrations_iff _).mp h).2
    exact ⟨fun _ _ _ hi => hasLiftingProperty_of_wfs _ _ hi.1 h,
      (weak_iff _).mpr (restriction_weak f)⟩

theorem acyclic_wfs : IsWeakFactorizationSystem acyclic.{u} fib := by
  have := factor.{u}
  exact IsWeakFactorizationSystem.mk' _ _ fun i _ hi hp => hp i hi

theorem cof_wfs : IsWeakFactorizationSystem cofs.{u} (fib ⊓ weak) := by
  rw [unchanged]
  infer_instance

@[instance_reducible]
def structureOn : ModelCategory Cubes.{u} := by
  letI : CategoryWithFibrations Cubes.{u} := ⟨fib⟩
  letI : CategoryWithWeakEquivalences Cubes.{u} := ⟨weak⟩
  exact @ModelCategory.mk' _ _ _ _ _ _ _ (by
    change weak.{u}.HasTwoOutOfThreeProperty
    infer_instance) cof_wfs acyclic_wfs

end Model
end Reflect
end RSTT.Triangulated
