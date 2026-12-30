import TriangulatedModel.CrispAction

/-!
# Axiom 8 with parameters and injective replacement

The ordinary map sends g to the composite of its interval power
with the counit. Its flat image extends along the two modal
replacements. Every extension is an equivalence, with a contractible
type of witnesses under every further substitution.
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

namespace Crisp
open Universe.Split
variable {K : SSet.{u}} (n : ℕ)

variable (D A : Fam K)

abbrev raw (B : Fam K) := base.obj (points.obj B)

abbrev induced : raw (src n D A) ⟶ raw (tgt n D A) :=
  base.map (points.map (ordinary n D A))

theorem iso : IsIso (induced n D A) := by
  unfold induced
  rw [point_action]
  infer_instance

variable (S : Replacement (raw (src n D A))) (T : Replacement (raw (tgt n D A)))

theorem lift : ∃ g : S.q ⟶ T.q, S.i ≫ g = induced n D A ≫ T.i := by
  have := (cof_iff _).mpr S.mono
  have sq : CommSq ((induced n D A ≫ T.i).left) S.i.left T.q.hom S.q.hom :=
    ⟨(Over.w _).trans (Over.w _).symm⟩
  exact ⟨Over.homMk sq.lift sq.fac_right,Over.OverMorphism.ext sq.fac_left⟩

def forward : S.q ⟶ T.q := (lift n D A S T).choose

theorem forward_beta : S.i ≫ forward n D A S T = induced n D A ≫ T.i :=
  (lift n D A S T).choose_spec

theorem weak {g : S.q ⟶ T.q} (e : S.i ≫ g = induced n D A ≫ T.i) :
    WeakEquivalence g.left := by
  have := iso n D A
  have : IsIso (induced n D A).left := (Over.forget _).map_isIso (induced n D A)
  have w : S.i.left ≫ g.left = (induced n D A).left ≫ T.i.left :=
    congrArg (fun t => Over.Hom.left t) e
  rw [← weakEquivalence_precomp_iff S.i.left,w]
  infer_instance

theorem internal {g : S.q ⟶ T.q} (e : S.i ≫ g = induced n D A ≫ T.i)
    {Γ : Cubes.{u}} (x : Γ ⟶ constant.obj K) :
    (∃ w : Γ ⟶ Fibers.isEquiv g, w ≫ Fibers.proof g = x) ∧
      trivialFibrations _ (pullback.fst x (Fibers.proof g)) := by
  have := weak n D A S T e
  have w := Fibers.total x g
  exact ⟨(Fibers.detects g x).mpr w,Fibers.unique g x w⟩

theorem axiom8 :
    ∃ g : S.q ⟶ T.q, S.i ≫ g = induced n D A ≫ T.i ∧
      ∀ {Γ : Cubes.{u}} (x : Γ ⟶ constant.obj K),
        trivialFibrations _ (pullback.fst x (Fibers.proof g)) :=
  ⟨forward n D A S T,forward_beta n D A S T,fun x =>
    (internal n D A S T (forward_beta n D A S T) x).2⟩

end Crisp
end RSTT.Triangulated
