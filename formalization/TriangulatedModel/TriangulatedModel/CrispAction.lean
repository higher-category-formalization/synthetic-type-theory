import TriangulatedModel.CrispTerms

/-!
# Computing the ordinary map before applying flat

The parameter of a family of maps is held constant in the interval
coordinates. The resulting ordinary map becomes exactly the vertical
adjunction isomorphism at the point.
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

def dropN (n : ℕ) (X : Shape) : (extendN n).obj X ⟶ X :=
  Nat.rec (motive := fun k => (extendN k).obj X ⟶ X) (𝟙 _)
    (fun _ f => Shape.drop _ ≫ f) n

theorem natural {X Y : Shape} (i : X ⟶ Y) :
    (extendN n).map i ≫ dropN n Y = dropN n X ≫ i := by
  induction n with
  | zero => exact (Category.comp_id i).trans (Category.id_comp i).symm
  | succ n h =>
    have e : Shape.extend.map ((extendN n).map i) ≫ Shape.drop _ =
        Shape.drop _ ≫ (extendN n).map i := rfl
    change Shape.extend.map _ ≫ Shape.drop _ ≫ dropN n Y = (Shape.drop _ ≫ dropN n X) ≫ i
    rw [← Category.assoc,e,Category.assoc,h,Category.assoc]

def extend : D ⟶ (P n).obj D :=
  Over.homMk (show D.left ⟶ (Tiny.P n).obj D.left from
    { app := fun X => D.left.map (dropN n X.unop).op
      naturality := by
        intro X Y i
        change _ ≫ _ = _ ≫ D.left.map ((extendN n).map i.unop).op
        rw [← D.left.map_comp,← D.left.map_comp,← op_comp,natural]
        rfl })
    (by
      ext X : 2
      exact (D.hom.naturality (dropN n X.unop).op).trans (Category.comp_id _))

theorem extend_constant {X : Over K} (f : base.obj X ⟶ D) :
    f ≫ extend n D = (P n).map f := by
  apply Over.OverMorphism.ext
  ext Y : 2
  exact ((f.left.naturality (dropN n Y.unop).op).symm.trans (Category.id_comp _))

abbrev src := maps D ((R n).obj A)
abbrev tgt := maps ((P n).obj D) A

def direct : (product ((P n).obj D)).obj (src n D A) ⟶ A :=
  (product ((P n).obj D)).map (extend n (src n D A)) ≫
    (commute n D).inv.app (src n D A) ≫
      (P n).map (ev D ((R n).obj A)) ≫ ε n A

def ordinary : src n D A ⟶ tgt n D A :=
  (adj ((P n).obj D)).homEquiv _ _ (direct n D A)

theorem direct_natural {X : Over K} (f : base.obj X ⟶ src n D A) :
    (product ((P n).obj D)).map f ≫ direct n D A =
      action n D A ((product D).map f ≫ ev D ((R n).obj A)) := by
  rw [direct,action,← Category.assoc,← Functor.map_comp,extend_constant]
  have w := (commute n D).inv.naturality f
  change (product ((P n).obj D)).map ((P n).map f) ≫ _ =
    _ ≫ (P n).map ((product D).map f) at w
  rw [← Category.assoc,w,Category.assoc,← Category.assoc ((P n).map _),← Functor.map_comp]
  rfl

theorem eval_name {X : Over K} (f : base.obj X ⟶ maps D A) :
    (parameters D).homEquiv X A ((product D).map f ≫ ev D A) = atBase.homEquiv X _ f := by
  have e : ((adj D).homEquiv (base.obj X) A).symm f =
      (product D).map f ≫ ev D A := (adj D).homEquiv_counit _ _ f
  rw [← e,parameters,Adjunction.comp_homEquiv]
  exact congrArg (atBase.homEquiv X _) (((adj D).homEquiv _ _).apply_symm_apply f)

theorem point_action : points.map (ordinary n D A) = (transpose n D).hom.app A := by
  let X := points.obj (src n D A)
  let f := (atBase.homEquiv X (src n D A)).symm (𝟙 X)
  have t : atBase.homEquiv X (src n D A) f = 𝟙 X :=
    (atBase.homEquiv X _).apply_symm_apply _
  have e := computes n D A ((product D).map f ≫ ev D ((R n).obj A))
  rw [eval_name,t,Category.id_comp,← direct_natural] at e
  refine Eq.trans ?_ e.symm
  rw [parameters,Adjunction.comp_homEquiv]
  change _ = atBase.homEquiv X _
    ((adj ((P n).obj D)).homEquiv _ _ ((product ((P n).obj D)).map f ≫ direct n D A))
  rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right,t,Category.id_comp]
  rfl

end Crisp
end RSTT.Triangulated
