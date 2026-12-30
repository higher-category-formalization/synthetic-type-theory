import TriangulatedModel.FunctionPath
import TriangulatedModel.BasedStability

/-! # Substitution in the action of an ordinary function on paths -/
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


namespace Context.Family
variable {Γ Δ : Cubes.{u}} (A B : Family Γ) (f : (B.pull A.projection).Value)
  (x y : A.Value) (p : (A.identity x y).Value) (k : Δ ⟶ Γ)
  (g : ((B.pull k).pull (A.pull k).projection).Value) (e : g.val = A.lift k ≫ f.val)

private theorem same_ind (D : Display.{u}) (s t : (A.dependent x).total ⟶ D.V)
    (d : ((Family.mk D s).pull (A.atRefl x)).Value)
    (v : ((Family.mk D t).pull (A.atRefl x)).Value) (h : s = t) (w : d.val = v.val) :
    (A.ind x _ d y p).val = (A.ind x _ v y p).val := by
  subst t
  rw [Subtype.ext w]

include e

theorem atArg_pull :
    ((A.pull k).atArg (B.pull k) g (substitute x k)).val = k ≫ (A.atArg B f x).val := by
  change (A.pull k).graph (substitute x k) ≫ g.val = k ≫ A.graph x ≫ f.val
  rw [e,← Category.assoc,graph_lift,Category.assoc]

theorem apMotive_pull :
    ((A.pull k).apMotive (B.pull k) g (substitute x k)).name =
      A.basedLift x k ≫ (A.apMotive B f x).name := by
  apply pullback.hom_ext (f := B.d.p) (g := B.d.p)
  · change pullback.lift _ _ _ ≫ _ = (_ ≫ pullback.lift _ _ _) ≫ _
    erw [pullback.lift_fst,Category.assoc,pullback.lift_fst]
    change (A.pull k).drop (substitute x k) ≫ ((A.pull k).atArg (B.pull k) g _).val =
      A.basedLift x k ≫ A.drop x ≫ (A.atArg B f x).val
    rw [atArg_pull A B f x k g e,← Category.assoc (A.basedLift _ _),basedLift_drop]
    exact (Category.assoc _ _ _).symm
  · change pullback.lift _ _ _ ≫ _ = (_ ≫ pullback.lift _ _ _) ≫ _
    erw [pullback.lift_snd,Category.assoc,pullback.lift_snd]
    change ((A.pull k).dependent (substitute x k)).projection ≫ g.val =
      A.basedLift x k ≫ (A.dependent x).projection ≫ f.val
    rw [e,← Category.assoc (A.basedLift _ _),basedLift_proj,Category.assoc]

theorem ap_pull :
    ((A.pull k).ap (B.pull k) g (substitute x k) (substitute y k) (A.pathChange x k y p)).val =
      k ≫ (A.ap B f x y p).val := by
  refine Eq.trans ?_ (A.ind_pull x (A.apMotive B f x) (A.apBranch B f x) k y p)
  refine same_ind (A.pull k) (substitute x k) (substitute y k) (A.pathChange x k y p)
    B.d.identity _ _ ((A.pull k).apBranch (B.pull k) g (substitute x k))
    (A.basedCase x (A.apMotive B f x) (A.apBranch B f x) k)
    (apMotive_pull A B f x k g e) ?_
  change ((A.pull k).atArg (B.pull k) g (substitute x k)).val ≫ Identity.refl B.d.p =
    k ≫ (A.atArg B f x).val ≫ Identity.refl B.d.p
  rw [atArg_pull A B f x k g e,Category.assoc]

end Context.Family
end RSTT.Triangulated
