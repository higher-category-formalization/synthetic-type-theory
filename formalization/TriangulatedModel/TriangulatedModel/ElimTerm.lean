import TriangulatedModel.Elimination

/-! # Instantiating the universal lifting problem and its computation -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (R : Rule A.d) (M : Family A.total)

abbrev start := R.atName A.name
abbrev firstProjection := pullback.fst A.name R.p
abbrev secondProjection := pullback.snd A.name R.p

def args : pullback A.name R.p ⟶ pullback (A.d.base M.d) R.p :=
  pullback.lift (A.firstProjection R ≫ A.encode M) (A.secondProjection R)
    (by rw [Category.assoc,encode_base]; exact pullback.condition)

@[reassoc] theorem args_fst : A.args R M ≫ R.source M.d = A.firstProjection R ≫ A.encode M :=
  pullback.lift_fst _ _ _

@[reassoc] theorem args_snd :
    A.args R M ≫ pullback.snd (A.d.base M.d) R.p = A.secondProjection R :=
  pullback.lift_snd _ _ _

theorem args_square :
    IsPullback (A.args R M) (A.firstProjection R) (R.source M.d) (A.encode M) := by
  refine IsPullback.of_right ?_ (A.args_fst R M)
    (IsPullback.of_hasPullback (A.d.base M.d) R.p).flip
  rw [args_snd,encode_base]
  exact (IsPullback.of_hasPullback A.name R.p).flip

@[reassoc] theorem start_fst : A.start R ≫ A.projection = A.firstProjection R :=
  R.atName_fst _

@[reassoc] theorem start_snd : A.start R ≫ A.coord = A.secondProjection R ≫ R.i :=
  R.atName_snd _

@[reassoc] theorem args_enter :
    A.args R M ≫ R.atName (A.d.base M.d) = A.start R ≫ A.input M := by
  apply pullback.hom_ext (f := A.d.base M.d) (g := A.d.p)
  · rw [Category.assoc,Rule.atName_fst,Category.assoc]
    exact (A.args_fst R M).trans ((A.start_fst_assoc R _).symm.trans
      (congrArg (A.start R ≫ ·) (A.input_fst M).symm))
  · rw [Category.assoc,Rule.atName_snd,args_snd_assoc,Category.assoc (A.start R)]
    exact (A.start_snd R).symm.trans (congrArg (A.start R ≫ ·) (A.input_snd M).symm)

variable (b : (M.pull (A.start R)).Value)

def branchMap : pullback A.name R.p ⟶ pullback (R.test M.d) M.d.p :=
  pullback.lift (A.args R M) b.val
    (by rw [Rule.test,args_enter_assoc,input_read]; exact b.2.symm)

theorem branch_fst : A.branchMap R M b ≫ R.branch M.d = A.args R M := pullback.lift_fst _ _ _
theorem branch_snd : A.branchMap R M b ≫ R.branchValue M.d = b.val := pullback.lift_snd _ _ _

theorem branch_parameters :
    ∃! z : Γ ⟶ R.parameters M.d, z ≫ R.parameter M.d = A.encode M ∧
      ∃ k, k ≫ pullback.fst (R.parameter M.d) (R.source M.d) = A.firstProjection R ≫ z ∧
        k ≫ pullback.snd _ _ = A.args R M ∧
        k ≫ Products.ev (R.source M.d) (R.branch M.d) = A.branchMap R M b :=
  Products.universal _ _ (A.args_square R M) (A.branchMap R M b) (A.branch_fst R M b)

def branchName := (A.branch_parameters R M b).exists.choose
theorem branch_over : A.branchName R M b ≫ R.parameter M.d = A.encode M :=
  (A.branch_parameters R M b).exists.choose_spec.1

def argument := (A.branch_parameters R M b).exists.choose_spec.2.choose
theorem argument_fst : A.argument R M b ≫ pullback.fst _ _ =
    A.firstProjection R ≫ A.branchName R M b :=
  (A.branch_parameters R M b).exists.choose_spec.2.choose_spec.1

theorem argument_snd : A.argument R M b ≫ pullback.snd _ _ = A.args R M :=
  (A.branch_parameters R M b).exists.choose_spec.2.choose_spec.2.1

theorem argument_ev : A.argument R M b ≫ Products.ev (R.source M.d) (R.branch M.d) =
    A.branchMap R M b := (A.branch_parameters R M b).exists.choose_spec.2.choose_spec.2.2

def instanceMap : A.total ⟶ pullback (R.parameter M.d) (A.d.input M.d) :=
  pullback.lift (A.projection ≫ A.branchName R M b) (A.input M)
    (by rw [Category.assoc,branch_over,input_fst])

theorem instance_fst : A.instanceMap R M b ≫ pullback.fst _ _ =
    A.projection ≫ A.branchName R M b := pullback.lift_fst _ _ _

theorem instance_snd : A.instanceMap R M b ≫ pullback.snd _ _ = A.input M :=
  pullback.lift_snd _ _ _

theorem instance_enter :
    A.start R ≫ A.instanceMap R M b = A.argument R M b ≫ R.enter M.d := by
  have ef : R.enter M.d ≫ pullback.fst (R.parameter M.d) (A.d.input M.d) =
      pullback.fst (R.parameter M.d) (R.source M.d) := Universe.Split.act_first _ _
  have es : R.enter M.d ≫ pullback.snd (R.parameter M.d) (A.d.input M.d) =
      pullback.snd (R.parameter M.d) (R.source M.d) ≫ R.atName (A.d.base M.d) :=
    Universe.Split.act_second _ _
  apply pullback.hom_ext
  · rw [Category.assoc,instance_fst,start_fst_assoc,Category.assoc,ef,argument_fst]
  · rw [Category.assoc,instance_snd,Category.assoc,es,← Category.assoc,argument_snd,args_enter]

def eliminate : M.Value :=
  ⟨A.instanceMap R M b ≫ R.extend M.d,by
    rw [Category.assoc,Rule.extend_over,Rule.motive,← Category.assoc,instance_snd,input_read]⟩

theorem eliminate_beta : substitute (A.eliminate R M b) (A.start R) = b := by
  apply Subtype.ext
  change A.start R ≫ A.instanceMap R M b ≫ R.extend M.d = _
  rw [← Category.assoc,instance_enter,Category.assoc,Rule.extend_enter,Rule.premise,
    ← Category.assoc,argument_ev,branch_snd]

end RSTT.Triangulated.Context.Family
