import CubicalReflection.Site
import HigherToposTheory.Chapter1.BisimplicialReedyInjective
import HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.KanModelStructure
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-! Injective structures on small diagrams of spaces.
The universe change follows HTT A.2.9.21 in HigherToposTheory. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

structure Compatible {I : Type} [SmallCategory I] (M : ModelCategory (I ⥤ SSet.{u})) : Prop where
  cof : letI := M; cofibrations _ = injectiveCofibrations I SSet.{u}
  fib : letI := M; fibrations _ = injectiveFibrations I SSet.{u}
  weak : letI := M; weakEquivalences _ = diagramWeakEquivalences I SSet.{u}

/-- Change the universe of the indexing category only. Values keep their
given universe and the original maps test all three classes. -/
theorem exists_model (I : Type) [SmallCategory I] :
    ∃ M : ModelCategory (I ⥤ SSet.{u}), Compatible M := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : MorphismProperty.IsSmall.{u} SSet.modelCategoryQuillen.I.{u} :=
    MorphismProperty.isSmall_ofHoms _
  have gen : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  let J := AsSmall.{u} I
  let e : (I ⥤ SSet.{u}) ≌ J ⥤ SSet.{u} := AsSmall.equiv.congrLeft
  obtain ⟨N, _, _, _, _, hcN, hwN, hfN, _⟩ := exists_injectiveDiagramModelCategory J SSet.{u}
    SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J gen SSet.modelCategoryQuillen.fibrations_eq.symm
  let : ModelCategory (J ⥤ SSet.{u}) := N
  have level (P : MorphismProperty SSet.{u}) :
      P.functorCategory I = (P.functorCategory J).inverseImage e.functor := by
    ext A B f
    exact ⟨fun h j => h (AsSmall.down.obj j), fun h j => h (AsSmall.up.obj j)⟩
  let : CategoryWithCofibrations (I ⥤ SSet.{u}) := ⟨injectiveCofibrations I SSet.{u}⟩
  let : CategoryWithFibrations (I ⥤ SSet.{u}) := ⟨injectiveFibrations I SSet.{u}⟩
  let : CategoryWithWeakEquivalences (I ⥤ SSet.{u}) := ⟨diagramWeakEquivalences I SSet.{u}⟩
  have hc : cofibrations (I ⥤ SSet.{u}) = (cofibrations (J ⥤ SSet.{u})).inverseImage e.functor := by
    rw [hcN]
    exact level (cofibrations _)
  have hw : weakEquivalences (I ⥤ SSet.{u}) =
      (weakEquivalences (J ⥤ SSet.{u})).inverseImage e.functor := by
    rw [hwN]
    exact level (weakEquivalences _)
  have hf : fibrations (I ⥤ SSet.{u}) = (fibrations (J ⥤ SSet.{u})).inverseImage e.functor := by
    rw [hfN]
    ext A B f
    constructor
    · intro h C D g hg
      have k := h (e.inverse.map g) ⟨fun j => hg.1 (AsSmall.up.obj j),
        fun j => hg.2 (AsSmall.up.obj j)⟩
      let eg : Arrow.mk (e.functor.map (e.inverse.map g)) ≅ Arrow.mk g :=
        Arrow.isoMk (e.counitIso.app C) (e.counitIso.app D) (e.counitIso.hom.naturality g).symm
      exact (HasLiftingProperty.iff_of_arrow_iso_left eg _).1
        ((e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 k)
    · intro h C D g hg
      apply (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1
      exact h _ ⟨fun j => hg.1 (AsSmall.down.obj j), fun j => hg.2 (AsSmall.down.obj j)⟩
  exact ⟨ModelCategory.transport e hc hf hw, rfl, rfl, rfl⟩

scoped instance model {I : Type} [SmallCategory I] : ModelCategory (I ⥤ SSet.{u}) :=
  (exists_model I).choose

theorem classes (I : Type) [SmallCategory I] : Compatible (model.{u} (I := I)) :=
  (exists_model I).choose_spec

variable {I J : Type} [SmallCategory I] [SmallCategory J]

theorem cof_iff {X Y : I ⥤ SSet.{u}} (p : X ⟶ Y) : Cofibration p ↔ Mono p := by
  rw [cofibration_iff, (classes I).cof, injectiveCofibrations_iff, NatTrans.mono_iff_mono_app]
  exact forall_congr' fun d => SSet.modelCategoryQuillen.cofibration_iff (p.app d)

theorem weak_iff {X Y : I ⥤ SSet.{u}} (p : X ⟶ Y) :
    WeakEquivalence p ↔ ∀ d, WeakEquivalence (p.app d) := by
  rw [weakEquivalence_iff, (classes I).weak]
  exact forall_congr' fun d => (weakEquivalence_iff _).symm

theorem fib_iff {X Y : Simplices.{u}} (p : X ⟶ Y) :
    Fibration p ↔ IsReedyFibration p := by
  rw [fibration_iff, (classes _).fib, BisimplicialReedy.injectiveFibrations_iff_boundaryMatching]

theorem change_quillen (f : I ⥤ J) : IsQuillenAdjunction (f.ranAdjunction SSet.{u}) := by
  constructor
  · intro X Y a h
    rw [(classes I).cof]
    rw [(classes J).cof] at h
    exact fun i => h (f.obj i)
  · intro X Y a h
    change cofibrations _ _ ∧ weakEquivalences _ _
    change cofibrations _ a ∧ weakEquivalences _ a at h
    rw [(classes I).cof, (classes I).weak]
    rw [(classes J).cof, (classes J).weak] at h
    exact ⟨fun i => h.1 (f.obj i), fun i => h.2 (f.obj i)⟩

theorem inclusion_quillen : IsQuillenAdjunction inclusion.{u} :=
  change_quillen Shape.incl.op

theorem tiny_quillen : IsQuillenAdjunction tiny.{u} :=
  change_quillen Shape.extend.op

end
end TinyInterval.Derived
