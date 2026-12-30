import TriangulatedModel.ModelExtension
import TriangulatedModel.SmallTrivial
import TriangulatedModel.Ambient

/-!
# Small injective replacement of a row fibration

Use an arbitrary injective replacement R, whose fibers may be large.
On each small test it is weakly equivalent to a small model. The
classifier of small models of R and their equivalences therefore lifts
against all small monos. A global section gives a small family. The
ambient embedding turns the comparison into a trivial cofibration.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace Local
variable {B T E : Cubes.{u+1}} (r : T ⟶ B) [Fibration r]

abbrev proof := Fibers.proof (action r)
abbrev project := proof r ≫ tgt r

theorem classified {X : Cubes.{u+1}} (x : X ⟶ base r) :
    (∃ a : X ⟶ Fibers.isEquiv (action r), a ≫ proof r = x) ↔ WeakEquivalence (atCode r x) := by
  have : Fibration (Over.mk (display r)).hom := ((recognized _).mp ⟨_,_,square r⟩).2
  have : Fibration (Over.mk (pullback.fst (tgt r) r)).hom :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback (tgt r) r).flip (mem_fibrations _))
  exact Fibers.detects (action r) x

theorem relift {A X : Cubes.{u+1}} {i : A ⟶ X} [Mono i]
    {a : A ⟶ Fibers.isEquiv (action r)} {x : X ⟶ base r}
    (e : a ≫ proof r = i ≫ x) (w : WeakEquivalence (atCode r x)) :
    ∃ d : X ⟶ Fibers.isEquiv (action r), i ≫ d = a ∧ d ≫ proof r = x := by
  have : Fibration (Over.mk (display r)).hom := ((recognized _).mp ⟨_,_,square r⟩).2
  have : Fibration (Over.mk (pullback.fst (tgt r) r)).hom :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback (tgt r) r).flip (mem_fibrations _))
  have s : CommSq a i (proof r) x := ⟨e⟩
  have := Fibers.relative (action r) s w
  exact ⟨s.lift,s.fac_left,s.fac_right⟩

theorem trivial (h : ∀ ⦃X : Cubes.{u+1}⦄ (x : X ⟶ B), CellSmall X →
    Model (pullback.fst x r)) : trivialFibrations _ (project r) := by
  apply trivialFibration_of_small_tests.{u+1,u}
  intro A X i hA hX m
  constructor
  intro a x sq
  have e : (a ≫ proof r) ≫ tgt r = i ≫ x := (Category.assoc _ _ _).trans sq.w
  have w := (classified r (a ≫ proof r)).mp ⟨a,rfl⟩
  obtain ⟨z,iz,zt,wz⟩ := extend_code r (a ≫ proof r) i hA hX x e w (h x hX)
  obtain ⟨d,id,dz⟩ := relift r (a := a) iz.symm wz
  refine CommSq.HasLift.mk' ⟨d,id,?_⟩
  rw [project,← Category.assoc,dz,zt]

theorem global_model (h : trivialFibrations _ (project r)) :
    ∃ (V : Cubes.{u+1}) (q : V ⟶ B) (f : V ⟶ T),
      f ≫ r = q ∧ IsSmall q ∧ Fibration q ∧ WeakEquivalence f := by
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp h
  have : Cofibration (initial.to B) := (cof_iff _).mpr inferInstance
  have s : CommSq (initial.to _) (initial.to B) (project r) (𝟙 B) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let z := s.lift ≫ proof r
  have e : z ≫ tgt r = 𝟙 B := (Category.assoc _ _ _).trans s.fac_right
  have := (classified r z).mp ⟨s.lift,rfl⟩
  have t := target_sq r z
  rw [e] at t
  have := t.isIso_fst_of_isIso
  obtain ⟨sm,fib⟩ := (recognized _).mp ⟨_,_,source_sq r z⟩
  refine ⟨_,dom r z,atCode r z ≫ fromCod r z,?_,sm,fib,inferInstance⟩
  rw [Category.assoc,t.w,Category.comp_id,atCode_over]

theorem compare {p : E ⟶ B} (hp : IsSmall p) (hf : RowFib p)
    (R : Split.Replacement (Over.mk p)) :
    ∃ (V : Cubes.{u+1}) (q : V ⟶ B) (j : E ⟶ V),
      j ≫ q = p ∧ IsSmall q ∧ Fibration q ∧ WeakEquivalence j := by
  obtain ⟨V,q,f,e,sm,fq,wf⟩ := global_model R.q.hom
    (trivial R.q.hom (fun _ x hx => models hp hf R x hx))
  obtain ⟨j,_,jq,wj⟩ := restore e (initial.to E) (initial.to V) R.i.left
    (initialIsInitial.hom_ext _ _)
  exact ⟨V,q,j,jq.trans (Over.w R.i),sm,fq,wj⟩

end Local

theorem small_replacement {E B : Cubes.{u+1}} (p : E ⟶ B) (hp : IsSmall p) (hf : RowFib p) :
    ∃ (Y : Cubes.{u+1}) (q : Y ⟶ B) (j : E ⟶ Y),
      j ≫ q = p ∧ IsSmall q ∧ Fibration q ∧ trivialCofibrations _ j :=
  Ambient.upgrade p hp (Local.compare hp hf (Split.replace (Over.mk p)))

end RSTT.Triangulated.Universe
