import TriangulatedModel.Localization

/-!
# Recognition of local fibrations

The right lifting property alone detects the ambient fibration
and the dependent simpliciality predicate. Thus localization
specifies a class of maps in the original category.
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

theorem restriction_weak [WeakEquivalence k] : WeakEquivalence (restrict.map k) :=
  (weak_iff _).mpr fun d => (weak_iff k).mp inferInstance (Shape.incl.op.obj d)

theorem local_fibration (h : LocalFibration p) : Fibration p := by
  rw [fibration_iff,← trivialCofibrations_rlp]
  intro A C i hi
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp hi
  have := (cof_iff _).mp c
  have := restriction_weak i
  exact h i

theorem relative_test (h : LocalFibration p) [Mono k] [WeakEquivalence (restrict.map k)] :
    WeakEquivalence (Simplicial.Relative.test k p) := by
  let P := Functor.PullbackObjObj.ofHasPullback internalHom k p
  have t := ((mem_trivialFibrations_iff _).mp (enriched_of_lifts k p h P)).2
  let s := P.isPullback.map point
  have e : Simplicial.Relative.test k p = point.map P.π ≫ s.isoPullback.hom := by
    apply pullback.hom_ext
    · refine (Simplicial.Relative.test_first k p).trans (Eq.symm ?_)
      rw [Category.assoc]
      exact (congrArg (point.map P.π ≫ ·) s.isoPullback_hom_fst).trans
        ((point.map_comp _ _).symm.trans (congrArg point.map P.π_fst))
    · refine (Simplicial.Relative.test_second k p).trans (Eq.symm ?_)
      rw [Category.assoc]
      exact (congrArg (point.map P.π ≫ ·) s.isoPullback_hom_snd).trans
        ((point.map_comp _ _).symm.trans (congrArg point.map P.π_snd))
  have : WeakEquivalence (point.map P.π) := (weak_iff _).mp t (op star)
  rw [e]
  infer_instance

theorem localized : LocalFibration p ↔ Fibration p ∧ Local p := by
  constructor
  · intro h
    have := local_fibration p h
    refine ⟨this,(Simplicial.Relative.criterion p).mp ?_⟩
    intro U V i m a b c
    have := Simplicial.covers_iso c
    exact relative_test i p h
  · rintro ⟨_,h⟩ U V i m w
    exact lifts i p h

theorem internal_localization : LocalFibration p ↔ Fibration p ∧
    ∃ a : B ⟶ Simplicial.Family.type p, a ≫ Simplicial.Family.proof p = 𝟙 B := by
  rw [localized]
  exact and_congr_right fun _ => (Simplicial.Family.internal p).symm

end Reflect
end RSTT.Triangulated
