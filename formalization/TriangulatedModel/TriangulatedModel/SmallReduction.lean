import TriangulatedModel.SmallRaise
import TriangulatedModel.Slice
import UniverseExtension.Equivalence

/-!
# Reducing a diagram of small objects to the fiber universe

The entire diagram is transported along one isomorphism per object.
Cofibrations, weak equivalences, injective fibrations and pullback
squares descend. The injective fibration assertion in the other
direction uses the relative small testing theorem.
-/
open CategoryTheory Limits Opposite
open TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section

namespace RSTT.Triangulated.Universe
open SmallTest
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

theorem cubicalCofibrations : cofibrations Cubes.{u} = MorphismProperty.monomorphisms _ := by
  ext X Y f
  rw [← cofibration_iff,cof_iff]

theorem cubicalProper : IsRightProper Cubes.{u} := by
  apply (isRightProper_iff _).mpr
  intro A B C D p' q' q p sq hp hq
  rw [TinyInterval.Derived.weak_iff]
  intro j
  have hj : Fibration (p.app j) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact pointwise ((fibration_iff_small_tests.{u,0} p).mp hp) j
  exact (isRightProper_iff _).mp KanModelStructure.rightProper
    (sq.map ((evaluation _ _).obj j)) hj ((TinyInterval.Derived.weak_iff q).mp hq j)

abbrev CellSmall (X : Cubes.{u+1}) : Prop := ∀ j d, Small.{u} ((X.obj j).obj d)

abbrev upFunctor : Cubes.{u} ⥤ Cubes.{u+1} := raise.{u,u+1}

def faithful : upFunctor.{u}.FullyFaithful :=
  fullyFaithfulSSetULift.{u,u+1}.whiskeringRight Shapeᵒᵖ

theorem small_up (X : Cubes.{u}) : CellSmall (upFunctor.obj X) := by
  intro j d
  change Small.{u} (ULift.{u+1} ((X.obj j).obj d))
  infer_instance

theorem up_weak {P Q : Cubes.{u}} (g : P ⟶ Q) :
    WeakEquivalence (upFunctor.map g) ↔ WeakEquivalence g := by
  rw [TinyInterval.Derived.weak_iff,TinyInterval.Derived.weak_iff]
  apply forall_congr'; intro j
  rw [weakEquivalence_iff,weakEquivalence_iff]
  exact simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} (g.app j)

theorem up_mono {P Q : Cubes.{u}} (g : P ⟶ Q) :
    Mono (upFunctor.map g) ↔ Mono g := by
  constructor
  · intro h
    constructor; intro Z a b e
    apply faithful.map_injective
    apply (cancel_mono (upFunctor.map g)).mp
    rw [← Functor.map_comp,← Functor.map_comp,e]
  intro h
  rw [NatTrans.mono_iff_mono_app] at h ⊢
  intro j
  have := h j
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  exact fun _ _ e => ULift.ext ((mono_iff_injective ((g.app j).app d)).mp
    (inferInstance : Mono _) (congrArg ULift.down e))

theorem up_fibration {P Q : Cubes.{u}} (g : P ⟶ Q) :
    Fibration (upFunctor.map g) ↔ Fibration g := by
  refine ⟨fun h => ?_,fun _h => fibration_ulift g⟩
  rw [fibration_iff,← trivialCofibrations_rlp]
  intro A B i hi
  have t : trivialCofibrations _ (upFunctor.map i) :=
    ⟨(cofibration_iff _).mp ((cof_iff _).mpr ((up_mono _).mpr
      ((cof_iff _).mp ((mem_trivialCofibrations_iff _).mp hi).1))),
      (weakEquivalence_iff _).mp ((up_weak _).mpr ((mem_trivialCofibrations_iff _).mp hi).2)⟩
  have h' := MorphismProperty.hasLiftingProperty_of_wfs _ _ t (mem_fibrations (upFunctor.map g))
  constructor
  intro a b sq
  let s := sq.map upFunctor
  refine ⟨⟨{ l := faithful.preimage s.lift,fac_left := ?_,fac_right := ?_ }⟩⟩
  · apply faithful.map_injective
    rw [Functor.map_comp,faithful.map_preimage,s.fac_left]
  · apply faithful.map_injective
    rw [Functor.map_comp,faithful.map_preimage,s.fac_right]

theorem up_pullbacks : PreservesLimitsOfShape WalkingCospan upFunctor.{u} := by
  have : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{u+1,u} := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  unfold upFunctor raise
  infer_instance

structure Reduction (X : Cubes.{u+1}) where
  obj : Cubes.{u}
  iso : upFunctor.obj obj ≅ X

def reduce {X : Cubes.{u+1}} (h : CellSmall X) : Reduction X :=
  let t := small_iso.{u,u+1} X h
  ⟨t.choose,t.choose_spec.some⟩

namespace Reduction
variable {X Y Z W : Cubes.{u+1}} (a : Reduction X) (b : Reduction Y)
    (c : Reduction Z) (d : Reduction W)

def down (f : X ⟶ Y) : a.obj ⟶ b.obj :=
  faithful.preimage (a.iso.hom ≫ f ≫ b.iso.inv)

theorem lift_down (f : X ⟶ Y) :
    upFunctor.map (a.down b f) = a.iso.hom ≫ f ≫ b.iso.inv :=
  faithful.map_preimage _

@[reassoc]
theorem down_hom (f : X ⟶ Y) :
    upFunctor.map (a.down b f) ≫ b.iso.hom = a.iso.hom ≫ f := by
  rw [lift_down]; simp

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    a.down b f ≫ b.down c g = a.down c (f ≫ g) := by
  apply faithful.map_injective
  rw [Functor.map_comp,lift_down,lift_down,lift_down]
  simp

def compare (f : X ⟶ Y) : Arrow.mk (upFunctor.map (a.down b f)) ≅ Arrow.mk f :=
  Arrow.isoMk a.iso b.iso (down_hom _ _ _).symm

theorem fib (p : X ⟶ Y) [h : Fibration p] : Fibration (a.down b p) := by
  apply (up_fibration _).mp
  rw [fibration_iff]
  exact ((fibrations _).arrow_mk_iso_iff (a.compare b p)).mpr (mem_fibrations p)

theorem weak (p : X ⟶ Y) [h : WeakEquivalence p] : WeakEquivalence (a.down b p) := by
  apply (up_weak _).mp
  rw [weakEquivalence_iff]
  exact ((weakEquivalences _).arrow_mk_iso_iff (a.compare b p)).mpr (mem_weakEquivalences p)

theorem mono (p : X ⟶ Y) [Mono p] : Mono (a.down b p) := by
  apply (up_mono _).mp
  rw [lift_down]
  infer_instance

theorem pullback {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ W} {i : Z ⟶ W} (sq : IsPullback f g h i) :
    IsPullback (a.down b f) (a.down c g) (b.down d h) (c.down d i) := by
  have := faithful.faithful
  have := faithful.full
  apply IsPullback.of_map_of_faithful upFunctor
  exact sq.of_iso' a.iso b.iso c.iso d.iso (a.down_hom _ _).symm (a.down_hom _ _).symm
    (b.down_hom _ _).symm (c.down_hom _ _).symm

end Reduction
end RSTT.Triangulated.Universe
