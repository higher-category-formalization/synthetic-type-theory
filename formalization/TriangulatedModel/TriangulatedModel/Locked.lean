import TriangulatedModel.ModeAction
import TriangulatedModel.Substitution

/-!
# Annotated context extension

A substitution into Γ,x:(μ|A) gives a substitution into Γ together
with a term in its μ-lock. This determines the *raw* extension. A key
can observe the new variable in any stronger lock.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

open ModeAction
namespace Locked
variable {Γ Δ Θ : Cubes.{u}} (μ : Mode) (A : Family ((lock μ).obj Γ))

abbrev name := (adj μ).homEquiv Γ A.d.V A.name
abbrev total := pullback (name μ A) ((read μ).map A.d.p)
abbrev projection : total μ A ⟶ Γ := pullback.fst _ _
abbrev coord : total μ A ⟶ (read μ).obj A.d.E := pullback.snd _ _

theorem square : IsPullback (coord μ A) (projection μ A) ((read μ).map A.d.p) (name μ A) :=
  (IsPullback.of_hasPullback _ _).flip

theorem rows : Universe.RowFib (projection μ A) := by
  intro j
  have := (stable μ).rows A.d.p (fun d => Rows.component _ A.d.fib d) j
  exact (fibration_iff _).mpr ((fibrations _).of_isPullback
    ((square μ A).app j) (mem_fibrations _))

def newest : (A.pull ((lock μ).map (projection μ A))).Value :=
  ⟨((adj μ).homEquiv _ _).symm (coord μ A),by
    have w := (adj μ).homEquiv_naturality_right_square (projection μ A) (name μ A)
      (coord μ A) A.d.p (square μ A).w.symm
    unfold name at w
    rw [Equiv.symm_apply_apply] at w
    exact w.symm⟩

def pair (f : Δ ⟶ Γ) (a : (A.pull ((lock μ).map f)).Value) : Δ ⟶ total μ A :=
  pullback.lift f ((adj μ).homEquiv _ _ a.val)
    ((adj μ).homEquiv_naturality_left_square f A.name a.val A.d.p a.2.symm)

@[reassoc] theorem pair_projection (f : Δ ⟶ Γ) (a : (A.pull ((lock μ).map f)).Value) :
    pair μ A f a ≫ projection μ A = f := pullback.lift_fst _ _ _

@[reassoc] theorem pair_coord (f : Δ ⟶ Γ) (a : (A.pull ((lock μ).map f)).Value) :
    pair μ A f a ≫ coord μ A = (adj μ).homEquiv _ _ a.val := pullback.lift_snd _ _ _

@[reassoc] theorem pair_newest (f : Δ ⟶ Γ) (a : (A.pull ((lock μ).map f)).Value) :
    (lock μ).map (pair μ A f a) ≫ (newest μ A).val = a.val := by
  change _ ≫ ((adj μ).homEquiv _ _).symm (coord μ A) = _
  rw [← Adjunction.homEquiv_naturality_left_symm, pair_coord]
  exact ((adj μ).homEquiv _ _).symm_apply_apply _

theorem ext {f g : Δ ⟶ total μ A} (w : f ≫ projection μ A = g ≫ projection μ A)
    (e : (lock μ).map f ≫ (newest μ A).val = (lock μ).map g ≫ (newest μ A).val) :
    f = g := by
  apply (square μ A).hom_ext _ w
  change _ ≫ ((adj μ).homEquiv _ _).symm (coord μ A) =
    _ ≫ ((adj μ).homEquiv _ _).symm (coord μ A) at e
  rw [← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_left_symm] at e
  exact ((adj μ).homEquiv _ _).symm.injective e

theorem eta : pair μ A (projection μ A) (newest μ A) = 𝟙 _ :=
  ext μ A ((pair_projection μ A _ _).trans (Category.id_comp _).symm)
    ((pair_newest μ A _ _).trans (by rw [(lock μ).map_id,Category.id_comp]))

abbrev subst (f : Δ ⟶ Γ) := A.pull ((lock μ).map f)

theorem name_subst (f : Δ ⟶ Γ) : name μ (subst μ A f) = f ≫ name μ A :=
  (adj μ).homEquiv_naturality_left f A.name

def lift (f : Δ ⟶ Γ) : total μ (subst μ A f) ⟶ total μ A :=
  pullback.lift (projection μ (subst μ A f) ≫ f) (coord μ (subst μ A f))
    (by rw [Category.assoc,← name_subst]; exact (square μ _).w.symm)

@[reassoc] theorem lift_projection (f : Δ ⟶ Γ) :
    lift μ A f ≫ projection μ A = projection μ (subst μ A f) ≫ f := pullback.lift_fst _ _ _

@[reassoc] theorem lift_coord (f : Δ ⟶ Γ) :
    lift μ A f ≫ coord μ A = coord μ (subst μ A f) := pullback.lift_snd _ _ _

@[reassoc] theorem lift_newest (f : Δ ⟶ Γ) :
    (lock μ).map (lift μ A f) ≫ (newest μ A).val = (newest μ (subst μ A f)).val := by
  change _ ≫ ((adj μ).homEquiv _ _).symm (coord μ A) = _
  rw [← Adjunction.homEquiv_naturality_left_symm, lift_coord]
  rfl

theorem cartesian (f : Δ ⟶ Γ) :
    IsPullback (lift μ A f) (projection μ (subst μ A f)) (projection μ A) f := by
  apply IsPullback.of_right _ (lift_projection μ A f) (square μ A)
  rw [lift_coord, ← name_subst]
  exact square μ _

def access {ν : Mode} (h : Cell μ ν) :
    (A.pull ((key h).app _ ≫ (lock μ).map (projection μ A))).Value :=
  ⟨(key h).app _ ≫ (newest μ A).val,
    (substitute (newest μ A) ((key h).app _)).2.trans (Category.assoc _ _ _).symm⟩

theorem access_pair {ν : Mode} (h : Cell μ ν)
    (f : Δ ⟶ Γ) (a : (A.pull ((lock μ).map f)).Value) :
    (lock ν).map (pair μ A f a) ≫ (access μ A h).val = (key h).app Δ ≫ a.val := by
  change _ ≫ ((key h).app _ ≫ (newest μ A).val) = _
  rw [← Category.assoc, (key h).naturality, Category.assoc, pair_newest]

theorem access_subst {ν : Mode} (h : Cell μ ν) (f : Δ ⟶ Γ) :
    (lock ν).map (lift μ A f) ≫ (access μ A h).val = (access μ (subst μ A f) h).val := by
  change _ ≫ ((key h).app _ ≫ (newest μ A).val) = _
  rw [← Category.assoc, (key h).naturality, Category.assoc, lift_newest]
  rfl

end Locked
end RSTT.Triangulated.Context
