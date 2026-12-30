import TriangulatedModel.BranchSubstitution

/-!
# Dependent let-mod with strict substitution

A motive is over the outer annotated extension by a boxed type.
The branch is a value over the single composite annotation. Its
computation holds over the entire source, hence also at any term
introduced under the two locks.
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

open ModeAction RowProducts
namespace Locked
variable {Γ Δ : Cubes.{u}} (ν μ : Mode) (A : Family ((lock μ).obj ((lock ν).obj Γ)))
    (R : Factor μ A) (M : Family (target ν μ A R))
    (b : (M.pull (branch ν μ A R)).Value)

theorem problem :
    CommSq (combine ν μ A ≫ b.val) (enter ν μ A R) M.d.p M.name := by
  constructor
  have e : b.val ≫ M.d.p = branch ν μ A R ≫ M.name := b.2
  rw [Category.assoc,e,branch,Category.assoc,combine_separate_assoc]

def eliminate : M.Value :=
  ⟨solve (step ν μ A R) M.d.p (problem ν μ A R M b) (step_trivial ν μ A R),
    solve_bottom _ _ _ _⟩

theorem eliminate_beta :
    substitute (eliminate ν μ A R M b) (branch ν μ A R) = b := by
  have e : enter ν μ A R ≫ (eliminate ν μ A R M b).val = combine ν μ A ≫ b.val :=
    solve_top (step ν μ A R) M.d.p (problem ν μ A R M b) (step_trivial ν μ A R)
  apply Subtype.ext
  change branch ν μ A R ≫ (eliminate ν μ A R M b).val = b.val
  exact (Category.assoc (separate ν μ A) (enter ν μ A R) _).trans
    ((congrArg (separate ν μ A ≫ ·) e).trans (separate_combine_assoc ν μ A b.val))

def letMod (a : (boxAt μ A R).Value) : (M.pull (graph ν _ a)).Value :=
  substitute (eliminate ν μ A R M b) (graph ν _ a)

theorem letMod_beta (a : A.Value) :
    (letMod ν μ A R M b (introAt μ A R a)).val = introGraph ν μ A a ≫ b.val := by
  have e : branch ν μ A R ≫ (eliminate ν μ A R M b).val = b.val :=
    congrArg Subtype.val (eliminate_beta ν μ A R M b)
  change graph ν _ (introAt μ A R a) ≫ (eliminate ν μ A R M b).val = _
  rw [← branch_graph,Category.assoc,e]

variable (f : Δ ⟶ Γ)

def changeBranch :
    ((M.pull (changeTarget ν μ A f R)).pull (branch ν μ (nestedSubst ν μ A f) R)).Value :=
  ⟨changeSource ν μ A f ≫ b.val,by
    change (_ ≫ b.val) ≫ M.d.p = _ ≫ changeTarget ν μ A f R ≫ M.name
    have e : b.val ≫ M.d.p = branch ν μ A R ≫ M.name := b.2
    rw [Category.assoc,e]
    exact (Category.assoc (changeSource ν μ A f) (branch ν μ A R) M.name).symm.trans
      ((congrArg (· ≫ M.name) (branch_subst ν μ A f R)).trans (Category.assoc _ _ _))⟩

theorem eliminate_subst :
    eliminate ν μ (nestedSubst ν μ A f) R (M.pull (changeTarget ν μ A f R))
      (changeBranch ν μ A R M b f) =
      substitute (eliminate ν μ A R M b) (changeTarget ν μ A f R) := by
  apply Subtype.ext
  exact solve_subst (step ν μ A R) M.d.p (problem ν μ A R M b) (changeParam ν μ A f)
    (problem ν μ (nestedSubst ν μ A f) R _ (changeBranch ν μ A R M b f))
    (combine_subst_assoc ν μ A f b.val) rfl (step_trivial ν μ A R)

theorem letMod_subst (a : (boxAt μ A R).Value) :
    (letMod ν μ (nestedSubst ν μ A f) R (M.pull (changeTarget ν μ A f R))
      (changeBranch ν μ A R M b f) (changeTerm ν μ A f R a)).val =
      f ≫ (letMod ν μ A R M b a).val := by
  rw [letMod,eliminate_subst]
  change graph ν _ (changeTerm ν μ A f R a) ≫ changeTarget ν μ A f R ≫
    (eliminate ν μ A R M b).val = f ≫ graph ν _ a ≫ (eliminate ν μ A R M b).val
  rw [← Category.assoc,changeTerm_graph,Category.assoc]

end Locked
end RSTT.Triangulated.Context
