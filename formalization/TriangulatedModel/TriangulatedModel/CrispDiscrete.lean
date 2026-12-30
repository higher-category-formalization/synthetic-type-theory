import TriangulatedModel.CrispTests

/-!
# Relative internal equivalence and the discrete test

The counit of the flat box is an equivalence exactly when the
constant section of the actual slice interval function type is
one. Both predicates use fiberwise contractibility over the entire
simplicial parameter object.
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

namespace Crisp.Tests
open Universe.Split
variable {K : SSet.{u}}

variable {A B : Fam K}

def Witness (f : A ⟶ B) :=
  ∃ w : constant.obj K ⟶ Fibers.isEquiv f, w ≫ Fibers.proof f = 𝟙 _

theorem criterion [Fibration A.hom] [Fibration B.hom] (f : A ⟶ B) :
    Witness f ↔ WeakEquivalence f.left := by
  unfold Witness
  rw [Fibers.detects]
  constructor
  · intro h
    let x : Fam K := Over.mk (𝟙 _)
    have s (Z : Fam K) : IsIso (second x Z) :=
      (IsPullback.of_hasPullback (𝟙 _) Z.hom).isIso_snd_of_isIso
    have : WeakEquivalence ((act f).app x).left := h
    have := s A
    have := s B
    exact weakEquivalence_of_precomp_of_fac (act_second f x).symm
  · intro h
    exact Fibers.total _ _

theorem stable [Fibration A.hom] [Fibration B.hom] {f : A ⟶ B}
    (h : Witness f) {Γ : Cubes.{u}} (x : Γ ⟶ constant.obj K) :
    trivialFibrations _ (pullback.fst x (Fibers.proof f)) := by
  have := (criterion f).mp h
  exact Fibers.unique _ x (Fibers.total _ _)

variable (A)

def line : A ⟶ maps (axis K) A :=
  (adj (axis K)).homEquiv _ _ (Universe.Split.fst (axis K) A)

theorem line_eq :
    extend 1 A ≫ powerIso.hom.app A = line A := by
  have w : extend 1 A = powerAdj.homEquiv A A (Universe.Split.fst (axis K) A) := by
    unfold powerAdj
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
    let k := Over.postAdjunctionRight (Y := constant.obj K) cylinder
    have e : cylCompare.hom.app A ≫ Universe.Split.fst (axis K) A =
        ((k.homEquiv A A).symm (extend 1 A)) := by
      apply Over.OverMorphism.ext
      refine (cylinder_square A).isoPullback_hom_fst.trans ?_
      have w : constI A.left = cylinder.homEquiv A.left A.left
          (CartesianMonoidalCategory.fst _ _) := rfl
      have r := (cylinder.homEquiv A.left A.left).symm_apply_apply
        (CartesianMonoidalCategory.fst _ _)
      rw [← w,Adjunction.homEquiv_counit] at r
      rw [Adjunction.homEquiv_counit]
      exact r.symm
    rw [e]
    exact (k.homEquiv A A).apply_symm_apply _ |>.symm
  rw [w]
  exact compare_right powerAdj (adj (axis K)) _

theorem line_weak : WeakEquivalence (line A).left ↔ WeakEquivalence (constI A.left) := by
  rw [← line_eq,Over.comp_left]
  have : IsIso (powerIso.hom.app A).left :=
    (Over.forget _).map_isIso (powerIso.hom.app A)
  rw [weakEquivalence_postcomp_iff]
  rfl

def forget : raw A ⟶ A :=
  Over.homMk (RSTT.Triangulated.counit.app A.left) (by
    have h : RSTT.Triangulated.counit.app (constant.obj K) = 𝟙 _ := by
      ext X : 2
      exact Category.id_comp _
    exact ((RSTT.Triangulated.counit.naturality A.hom).symm.trans
      (congrArg (_ ≫ ·) h)).trans (Category.comp_id _))

variable (S : Replacement (raw A)) [Fibration A.hom]

theorem extend_counit : ∃ g : S.q ⟶ A, S.i ≫ g = forget A := by
  have := (cof_iff _).mpr S.mono
  have sq : CommSq (forget A).left S.i.left A.hom S.q.hom :=
    ⟨(Over.w _).trans (Over.w _).symm⟩
  exact ⟨Over.homMk sq.lift sq.fac_right,Over.OverMorphism.ext sq.fac_left⟩

theorem discrete {g : S.q ⟶ A} (e : S.i ≫ g = forget A) :
    Witness g ↔ Witness (line A) := by
  have := axis_fibration (K := K)
  have := maps_fib (axis K) A
  have h : S.i.left ≫ g.left = RSTT.Triangulated.counit.app A.left :=
    congrArg (fun z => Over.Hom.left z) e
  rw [criterion,criterion,line_weak,← weakEquivalence_precomp_iff S.i.left,h,discrete_iff]

theorem axiom5 :
    ∃ g : S.q ⟶ A, S.i ≫ g = forget A ∧ (Witness (line A) → Witness g) :=
  ⟨(extend_counit A S).choose,(extend_counit A S).choose_spec,
    (discrete A S (extend_counit A S).choose_spec).mpr⟩

end Crisp.Tests
end RSTT.Triangulated
