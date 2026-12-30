import TriangulatedModel.SectionAction
import TriangulatedModel.DependentPost

/-!
# The two dependent branches

Their product carries a universal pair of sections. The glue
and the evaluations of this pair specify a map to the context
of a path with two displayed endpoints.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}


namespace Branches
open Section Transport MonoidalClosed
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
  (M : Over Q.q.left)

abbrev lhs := atMap (inl f g Q) M
abbrev rhs := atMap (inr f g Q) M
abbrev pair := (product (rhs f g Q M)).obj (lhs f g Q M)
abbrev l := fst (rhs f g Q M) (lhs f g Q M)
abbrev r := snd (rhs f g Q M) (lhs f g Q M)

variable {K : Over B}

def param (a : K ⟶ lhs f g Q M) (b : K ⟶ rhs f g Q M) : K ⟶ pair f g Q M :=
  Over.homMk (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm))
    (by
      change _ ≫ pullback.snd _ _ ≫ _ = _
      rw [← Category.assoc,pullback.lift_snd]
      exact Over.w b)

theorem param_l (a : K ⟶ lhs f g Q M) (b : K ⟶ rhs f g Q M) :
    param f g Q M a b ≫ l f g Q M = a :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem param_r (a : K ⟶ lhs f g Q M) (b : K ⟶ rhs f g Q M) :
    param f g Q M a b ≫ r f g Q M = b :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

theorem param_ext {a b : K ⟶ pair f g Q M} (u : a ≫ l f g Q M = b ≫ l f g Q M)
    (v : a ≫ r f g Q M = b ≫ r f g Q M) : a = b :=
  Over.OverMorphism.ext (pullback.hom_ext
    (congrArg (fun z => Over.Hom.left z) u) (congrArg (fun z => Over.Hom.left z) v))

abbrev pathName := pullback.lift (src f g Q) (tgt f g Q) (path_over f g Q)

theorem path_data : pathName f g Q ≫ Identity.pair Q.q.hom =
    Identity.data Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q) := by
  unfold Identity.pair Identity.data
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst]
    apply endpoints_ext
    intro v
    rw [Category.assoc,endpoints_pre,endpoints_pre,← Category.assoc]
    cases v
    · exact congrArg (· ≫ Identity.singleton _) (pullback.lift_fst _ _ _)
    · exact congrArg (· ≫ Identity.singleton _) (pullback.lift_snd _ _ _)
  · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,← Category.assoc,
      ← Category.assoc (pathName f g Q)]
    exact congrArg (fun h => (h ≫ Q.q.hom) ≫ still pathWeight _) (pullback.lift_fst _ _ _)

def glue : A.left ⟶ Identity.Path Q.q.hom :=
  pullback.lift (curry (pathMap f g Q)) (pathName f g Q)
    ((path_boundary f g Q).trans (path_data f g Q).symm)

theorem glue_src : glue f g Q ≫ Contracts.src Q.q.hom = src f g Q := by
  rw [Contracts.src,← Category.assoc]
  exact (congrArg (· ≫ Identity.left Q.q.hom) (pullback.lift_snd _ _ _)).trans
    (pullback.lift_fst _ _ _)

theorem glue_tgt : glue f g Q ≫ Contracts.tgt Q.q.hom = tgt f g Q := by
  rw [Contracts.tgt,← Category.assoc]
  exact (congrArg (· ≫ Identity.right Q.q.hom) (pullback.lift_snd _ _ _)).trans
    (pullback.lift_snd _ _ _)

theorem glue_curve : glue f g Q ≫ Identity.curve Q.q.hom = curry (pathMap f g Q) :=
  pullback.lift_fst _ _ _

abbrev inputs : Over (pair f g Q M).left := Over.mk (first (pair f g Q M) A)

abbrev a0 := sub (pair f g Q M) f ≫ read _ _ (l f g Q M)
abbrev a1 := sub (pair f g Q M) g ≫ read _ _ (r f g Q M)
abbrev pathArg := second (pair f g Q M) A ≫ glue f g Q

theorem a0_base : a0 f g Q M ≫ M.hom = pathArg f g Q M ≫ Contracts.src Q.q.hom := by
  rw [a0,Category.assoc,read_over,← Category.assoc,act_second,Category.assoc,
    pathArg,Category.assoc (second _ _) (glue _ _ _),glue_src]
  rfl

theorem a1_base : a1 f g Q M ≫ M.hom = pathArg f g Q M ≫ Contracts.tgt Q.q.hom := by
  rw [a1,Category.assoc,read_over,← Category.assoc,act_second,Category.assoc,
    pathArg,Category.assoc (second _ _) (glue _ _ _),glue_tgt]
  rfl

abbrev label : (inputs f g Q M).left ⟶ Frame Q.q.hom M.hom :=
  pose _ _ _ _ _ (a0_base f g Q M) (a1_base f g Q M)

end Branches
end HomotopyPushout
end RSTT.Triangulated
