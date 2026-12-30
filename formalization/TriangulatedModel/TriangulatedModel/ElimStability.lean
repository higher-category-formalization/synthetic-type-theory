import TriangulatedModel.ElimTerm

/-! # Substitution for the dependent eliminator -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (R : Rule A.d) (M : Family A.total)
    (b : (M.pull (A.start R)).Value) (f : Δ ⟶ Γ)

def sourceFamily : Family Γ := ⟨⟨_,_,R.p,R.fib⟩,A.name⟩

abbrev branchLift := (A.sourceFamily R).lift f

@[reassoc] theorem branchLift_fst :
    A.branchLift R f ≫ A.firstProjection R = (A.pull f).firstProjection R ≫ f :=
  (A.sourceFamily R).lift_projection f

@[reassoc] theorem branchLift_snd :
    A.branchLift R f ≫ A.secondProjection R = (A.pull f).secondProjection R :=
  (A.sourceFamily R).lift_coord f

@[reassoc] theorem branchLift_start :
    A.branchLift R f ≫ A.start R = (A.pull f).start R ≫ A.lift f := by
  apply A.square.hom_ext
  · rw [Category.assoc, start_snd,branchLift_snd_assoc,Category.assoc,lift_coord,start_snd]
  · rw [Category.assoc,start_fst,branchLift_fst,Category.assoc,lift_projection,start_fst_assoc]

theorem args_pull :
    (A.pull f).args R (M.pull (A.lift f)) = A.branchLift R f ≫ A.args R M := by
  apply pullback.hom_ext
  · change _ ≫ Rule.source R (M.pull (A.lift f)).d = _ ≫ Rule.source R M.d
    refine ((A.pull f).args_fst R (M.pull (A.lift f))).trans ?_
    rw [encode_pull,Category.assoc,args_fst,branchLift_fst_assoc]
  · rw [args_snd,Category.assoc]
    exact (A.branchLift_snd R f).symm.trans (congrArg (A.branchLift R f ≫ ·) (A.args_snd R M).symm)

def branchPull : ((M.pull (A.lift f)).pull ((A.pull f).start R)).Value :=
  ⟨A.branchLift R f ≫ b.val,by
    have w : b.val ≫ M.d.p = A.start R ≫ M.name := b.2
    change (_ ≫ _) ≫ M.d.p = (A.pull f).start R ≫ A.lift f ≫ M.name
    rw [Category.assoc,w,branchLift_start_assoc]⟩

theorem branchMap_pull :
    (A.pull f).branchMap R (M.pull (A.lift f)) (A.branchPull R M b f) =
      A.branchLift R f ≫ A.branchMap R M b := by
  apply pullback.hom_ext
  · change _ ≫ R.branch (M.pull (A.lift f)).d = _ ≫ R.branch M.d
    refine ((A.pull f).branch_fst R (M.pull (A.lift f)) (A.branchPull R M b f)).trans ?_
    rw [args_pull,Category.assoc,branch_fst]
  · change _ ≫ R.branchValue (M.pull (A.lift f)).d = _ ≫ R.branchValue M.d
    refine ((A.pull f).branch_snd R (M.pull (A.lift f)) (A.branchPull R M b f)).trans ?_
    rw [Category.assoc,branch_snd]; rfl

theorem branchName_pull :
    (A.pull f).branchName R (M.pull (A.lift f)) (A.branchPull R M b f) =
      f ≫ A.branchName R M b := by
  have h := (A.pull f).branch_parameters R (M.pull (A.lift f)) (A.branchPull R M b f)
  refine h.unique h.exists.choose_spec ⟨?_,A.branchLift R f ≫ A.argument R M b,?_,?_,?_⟩
  · rw [encode_pull]
    exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (A.branch_over R M b))
  · rw [Category.assoc]
    exact (congrArg (A.branchLift R f ≫ ·) (A.argument_fst R M b)).trans
      (A.branchLift_fst_assoc R f _)
  · rw [Category.assoc,args_pull]
    exact congrArg (A.branchLift R f ≫ ·) (A.argument_snd R M b)
  · rw [Category.assoc,branchMap_pull]
    exact congrArg (A.branchLift R f ≫ ·) (A.argument_ev R M b)

theorem instance_pull :
    (A.pull f).instanceMap R (M.pull (A.lift f)) (A.branchPull R M b f) =
      A.lift f ≫ A.instanceMap R M b := by
  apply pullback.hom_ext
  · rw [instance_fst,branchName_pull,Category.assoc]
    exact (A.lift_projection_assoc f _).symm.trans
      (congrArg (A.lift f ≫ ·) (A.instance_fst R M b).symm)
  · rw [instance_snd,input_pull,Category.assoc]
    exact congrArg (A.lift f ≫ ·) (A.instance_snd R M b).symm

theorem eliminate_pull :
    (A.pull f).eliminate R (M.pull (A.lift f)) (A.branchPull R M b f) =
      substitute (A.eliminate R M b) (A.lift f) := by
  apply Subtype.ext
  dsimp only [eliminate,substitute]
  rw [instance_pull,Category.assoc]
  rfl

end RSTT.Triangulated.Context.Family
