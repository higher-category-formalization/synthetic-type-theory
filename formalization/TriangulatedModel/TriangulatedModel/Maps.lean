import TriangulatedModel.Products

/-!
# The universal family of functions

Take a slice exponential over the ordered pair of endpoints. Its
evaluation is displayed between the two pullbacks of the universal
family. Restriction to a code is implemented by Split.act.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Maps
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] kanQuillenModelCategory

abbrev pair := U.{u} ⨯ U.{u}
abbrev left : pair.{u} ⟶ U.{u} := prod.fst
abbrev right : pair.{u} ⟶ U.{u} := prod.snd
abbrev domain := Over.mk (pullback.fst left.{u} generic)
abbrev codomain := Over.mk (pullback.fst right.{u} generic)

abbrev base := (Split.maps domain.{u} codomain).left
abbrev ends : base.{u} ⟶ pair := (Split.maps domain codomain).hom
abbrev src : base.{u} ⟶ U := ends ≫ left
abbrev tgt : base.{u} ⟶ U := ends ≫ right

theorem first_fib {Z : Cubes.{u+1}} (f : Z ⟶ U.{u}) :
    Fibration (pullback.fst f generic) :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback f generic).flip ((fibration_iff _).mp fibration))

theorem ends_fibration : Fibration ends.{u} := by
  have h : Fibration domain.{u}.hom := first_fib _
  have g : Fibration codomain.{u}.hom := first_fib _
  have : Fibration (pullback.snd codomain.{u}.hom domain.hom) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  exact Products.fibration domain.{u}.hom (pullback.snd codomain.{u}.hom domain.hom)

abbrev srcDisplay := pullback.fst src.{u} generic
abbrev tgtDisplay := pullback.fst tgt.{u} generic

abbrev ev : pullback ends.{u} domain.hom ⟶ codomain.left := (Split.ev domain codomain).left

theorem ev_over : ev.{u} ≫ codomain.hom = pullback.snd ends.{u} domain.hom ≫ domain.hom :=
  Over.w (Split.ev domain codomain)

variable {E : Cubes.{u+1}} {k : E ⟶ base.{u}} {x : E ⟶ Total}

def argument (h : x ≫ generic = k ≫ src) : E ⟶ pullback ends domain.hom :=
  pullback.lift k (pullback.lift (k ≫ ends) x (by rw [Category.assoc,h]))
    (pullback.lift_fst _ _ _).symm

@[reassoc] theorem argument_fst (h : x ≫ generic = k ≫ src) :
    argument h ≫ pullback.fst ends.{u} domain.hom = k := pullback.lift_fst _ _ _

@[reassoc] theorem argument_snd (h : x ≫ generic = k ≫ src) :
    argument h ≫ pullback.snd ends.{u} domain.hom ≫ pullback.snd left.{u} generic = x := by
  rw [argument, pullback.lift_snd_assoc,pullback.lift_snd]

theorem argument_ext {a b : E ⟶ pullback ends.{u} domain.hom}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _)
    (d : a ≫ pullback.snd _ _ ≫ pullback.snd left.{u} generic =
      b ≫ pullback.snd _ _ ≫ pullback.snd left.{u} generic) : a = b := by
  apply pullback.hom_ext e
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ domain.hom = (_ ≫ _) ≫ domain.hom
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, e, Category.assoc]
  · rw [Category.assoc,Category.assoc]; exact d

def result (h : x ≫ generic = k ≫ src) : E ⟶ Total :=
  argument h ≫ ev ≫ pullback.snd right.{u} generic

theorem result_over (h : x ≫ generic = k ≫ src) : result h ≫ generic = k ≫ tgt := by
  rw [result,Category.assoc,Category.assoc,← pullback.condition]
  change _ ≫ ev ≫ codomain.hom ≫ right = _
  rw [← Category.assoc ev, ev_over, ← pullback.condition, ← Category.assoc (argument h),
    argument_fst_assoc, Category.assoc]

@[reassoc] theorem result_natural {F : Cubes.{u+1}} (f : F ⟶ E)
    (h : x ≫ generic = k ≫ src) :
    f ≫ result h = result (x := f ≫ x) (k := f ≫ k) (by rw [Category.assoc,h,Category.assoc]) := by
  rw [result,← Category.assoc,result]
  congr 1
  apply argument_ext
  · rw [Category.assoc,argument_fst,argument_fst]
  · rw [Category.assoc,argument_snd,argument_snd]

def action : pullback src.{u} generic ⟶ pullback tgt generic :=
  pullback.lift srcDisplay (result (k := srcDisplay) (x := pullback.snd src.{u} generic)
    pullback.condition.symm) (result_over _).symm

@[reassoc] theorem over : action.{u} ≫ tgtDisplay = srcDisplay := pullback.lift_fst _ _ _

theorem action_result (h : x ≫ generic = k ≫ src) :
    pullback.lift k x h.symm ≫ action ≫ pullback.snd tgt.{u} generic = result h := by
  rw [action,pullback.lift_snd]
  rw [result,← Category.assoc,result]
  congr 1
  apply argument_ext
  · rw [Category.assoc,argument_fst,argument_fst,pullback.lift_fst]
  · rw [Category.assoc,argument_snd,argument_snd,pullback.lift_snd]

abbrev opMap : Over.mk srcDisplay.{u} ⟶ Over.mk tgtDisplay := Over.homMk action over
abbrev atCode {A : Cubes.{u+1}} (a : A ⟶ base.{u}) :=
  ((Split.act opMap).app (Over.mk a)).left

end RSTT.Triangulated.Universe.Maps
