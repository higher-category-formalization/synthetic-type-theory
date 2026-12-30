import TriangulatedModel.Maps

/-! An exact classification bijection for function codes on arbitrary
pullback presentations of the domain. The input display can be kept
fixed when the output family varies. -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Maps
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] kanQuillenModelCategory

structure Data (A E : Cubes.{u+1}) where
  x : A ⟶ U.{u}
  y : A ⟶ U.{u}
  p : E ⟶ A
  arg : E ⟶ Total.{u}
  val : E ⟶ Total.{u}
  square : IsPullback arg p generic x
  out : val ≫ generic = p ≫ y

namespace Data
variable {A E : Cubes.{u+1}} (D : Data A E)
abbrev label := prod.lift D.x D.y

def input : E ⟶ domain.{u}.left :=
  pullback.lift (D.p ≫ D.label) D.arg (by rw [Category.assoc]; exact
    (congrArg (D.p ≫ ·) (prod.lift_fst _ _)).trans D.square.w.symm)

def output : E ⟶ codomain.{u}.left :=
  pullback.lift (D.p ≫ D.label) D.val (by rw [Category.assoc]; exact
    (congrArg (D.p ≫ ·) (prod.lift_snd _ _)).trans D.out.symm)

theorem pull : IsPullback D.p D.input D.label domain.hom := by
  have e : D.p ≫ D.label = D.input ≫ domain.hom := (pullback.lift_fst _ _ _).symm
  refine IsPullback.of_bot ?_ e (IsPullback.of_hasPullback left.{u} generic)
  rw [input,pullback.lift_snd]
  change IsPullback _ _ (D.label ≫ prod.fst) _
  rw [label,prod.lift_fst]
  exact D.square.flip

abbrev ctx := Over.mk D.label

def body : (Split.product domain.{u}).obj D.ctx ⟶ codomain :=
  Over.homMk (D.pull.isoPullback.inv ≫ D.output) (by
    change (_ ≫ D.output) ≫ codomain.{u}.hom =
      pullback.snd D.label domain.hom ≫ domain.hom
    have e : D.output ≫ codomain.{u}.hom = D.p ≫ D.label := pullback.lift_fst _ _ _
    rw [Category.assoc,e,← Category.assoc,D.pull.isoPullback_inv_fst,pullback.condition])

def code : A ⟶ base.{u} :=
  ((Split.adj domain).homEquiv D.ctx codomain D.body).left

theorem code_ends : D.code ≫ ends = D.label :=
  Over.w ((Split.adj domain).homEquiv D.ctx codomain D.body)

theorem code_src : D.code ≫ src = D.x := by
  rw [src,← Category.assoc,D.code_ends]; exact prod.lift_fst _ _

theorem code_tgt : D.code ≫ tgt = D.y := by
  rw [tgt,← Category.assoc,D.code_ends]; exact prod.lift_snd _ _

variable (z : A ⟶ base.{u}) (w : z ≫ ends = D.label)

def fiber (w : z ≫ ends = D.label) : D.ctx ⟶ Split.maps domain.{u} codomain :=
  Over.homMk z w

theorem valid (w : z ≫ ends = D.label) :
    D.arg ≫ generic = (D.p ≫ z) ≫ src := by
  rw [D.square.w,src,Category.assoc,← Category.assoc z,w]
  exact congrArg (D.p ≫ ·) (prod.lift_fst _ _).symm

theorem input_change (w : z ≫ ends = D.label) :
    D.pull.isoPullback.hom ≫ Split.changeBase (D.fiber z w) domain =
      argument (D.valid z w) := by
  apply argument_ext
  · rw [Category.assoc,argument_fst]
    change _ ≫ _ ≫ Split.first (Split.maps domain codomain) domain = _
    rw [Split.change_first, ← Category.assoc]
    exact congrArg (· ≫ z) D.pull.isoPullback_hom_fst
  · rw [Category.assoc,argument_snd]
    change _ ≫ _ ≫ Split.second (Split.maps domain codomain) domain ≫ _ = _
    rw [← Category.assoc (Split.changeBase _ _),Split.change_second,← Category.assoc]
    change (D.pull.isoPullback.hom ≫ pullback.snd D.label domain.hom) ≫ _ = _
    rw [D.pull.isoPullback_hom_snd,input,pullback.lift_snd]

theorem classify_iff (w : z ≫ ends = D.label) :
    z = D.code ↔ result (D.valid z w) = D.val := by
  let F := (Split.adj domain.{u}).homEquiv D.ctx codomain
  have eq : z = D.code ↔ F.symm (D.fiber z w) = D.body := by
    rw [Equiv.symm_apply_eq]
    exact ⟨fun e => Over.OverMorphism.ext e, fun e => congrArg (fun m => Over.Hom.left m) e⟩
  rw [eq]
  let t := F.symm (D.fiber z w)
  have output_eq : D.pull.isoPullback.hom ≫ D.body.left = D.output :=
    D.pull.isoPullback.hom_inv_id_assoc _
  have eval_eq : D.pull.isoPullback.hom ≫ t.left = argument (D.valid z w) ≫ ev := by
    rw [← D.input_change z w,Category.assoc]
    unfold t F
    rw [Adjunction.homEquiv_counit]
    rfl
  have e : D.pull.isoPullback.hom ≫ D.body.left ≫ pullback.snd right.{u} generic = D.val := by
    rw [← Category.assoc,output_eq,output,pullback.lift_snd]
  have r : D.pull.isoPullback.hom ≫ t.left ≫ pullback.snd right.{u} generic =
      result (D.valid z w) := by rw [← Category.assoc,eval_eq,Category.assoc]; rfl
  constructor
  · intro u
    rw [← r,show t = D.body from u,e]
  · intro u
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Over.w t).trans (Over.w D.body).symm
    · exact (cancel_epi D.pull.isoPullback.hom).mp (r.trans (u.trans e.symm))

theorem beta : result (D.valid D.code D.code_ends) = D.val :=
  (D.classify_iff D.code D.code_ends).mp rfl

end Data
end RSTT.Triangulated.Universe.Maps
