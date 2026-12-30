import TriangulatedModel.ModalBranch

/-!
# Substitution on the two telescopes of modal elimination

The name after substitution equals the composite name by adjunction
naturality. Both changes of context below preserve the projection and
the variable. The branch map commutes with them.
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
    (f : Δ ⟶ Γ)

abbrev nestedSubst := subst μ A ((lock ν).map f)

theorem combined_subst :
    combined ν μ (nestedSubst ν μ A f) = subst (ν ⋆ μ) (combined ν μ A) f := by
  apply congrArg (Family.mk A.d)
  change (compLock ν μ).inv.app Δ ≫ (lock μ).map ((lock ν).map f) ≫ A.name =
    (lock (ν ⋆ μ)).map f ≫ (compLock ν μ).inv.app Γ ≫ A.name
  exact ((compLock ν μ).inv.naturality_assoc f A.name).symm

theorem base_subst : base ν μ (nestedSubst ν μ A f) = f ≫ base ν μ A := by
  unfold base nestedSubst
  rw [name_subst,Adjunction.homEquiv_naturality_left]
  rfl

def changeParam : Over.mk (base ν μ (nestedSubst ν μ A f)) ⟶ Over.mk (base ν μ A) :=
  Over.homMk f (base_subst ν μ A f).symm

abbrev changeNested : nested ν μ (nestedSubst ν μ A f) ⟶ nested ν μ A :=
  (tensor (input ν μ A)).map (changeParam ν μ A f)

def changeSource : source ν μ (nestedSubst ν μ A f) ⟶ source ν μ A :=
  separate ν μ (nestedSubst ν μ A f) ≫ changeNested ν μ A f ≫ combine ν μ A

@[reassoc] theorem combine_subst :
    combine ν μ (nestedSubst ν μ A f) ≫ changeSource ν μ A f =
      changeNested ν μ A f ≫ combine ν μ A := by
  rw [changeSource,combine_separate_assoc]

theorem changeSource_fst :
    changeSource ν μ A f ≫ first ν μ A = first ν μ (nestedSubst ν μ A f) ≫ f := by
  have h : changeNested ν μ A f ≫ fst ν μ A = fst ν μ (nestedSubst ν μ A f) ≫ f :=
    pullback.lift_fst _ _ _
  rw [changeSource,Category.assoc,Category.assoc,combine_first,h,separate_fst_assoc]

theorem changeSource_snd :
    changeSource ν μ A f ≫ second ν μ A = second ν μ (nestedSubst ν μ A f) := by
  have h : changeNested ν μ A f ≫ snd ν μ A = snd ν μ (nestedSubst ν μ A f) :=
    pullback.lift_snd _ _ _
  rw [changeSource,Category.assoc,Category.assoc,combine_second,← Category.assoc (changeNested _ _ _ _),
    h,separate_snd_assoc]
  exact (congrArg (second ν μ (nestedSubst ν μ A f) ≫ ·)
    (Iso.inv_hom_id_app (compose ν μ) A.d.E)).trans (Category.comp_id _)

variable (R : Factor μ A)
abbrev changeTarget : target ν μ (nestedSubst ν μ A f) R ⟶ target ν μ A R :=
  (tensor (argument ν (boxed μ A.d R))).map (changeParam ν μ A f)

@[reassoc] theorem changeTarget_fst :
    changeTarget ν μ A f R ≫ projection ν (boxAt μ A R) =
      projection ν (boxAt μ (nestedSubst ν μ A f) R) ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc] theorem changeTarget_snd :
    changeTarget ν μ A f R ≫ coord ν (boxAt μ A R) =
      coord ν (boxAt μ (nestedSubst ν μ A f) R) :=
  pullback.lift_snd _ _ _

@[reassoc] theorem branch_subst :
    changeSource ν μ A f ≫ branch ν μ A R =
      branch ν μ (nestedSubst ν μ A f) R ≫ changeTarget ν μ A f R := by
  have h : changeNested ν μ A f ≫ enter ν μ A R =
      enter ν μ (nestedSubst ν μ A f) R ≫ changeTarget ν μ A f R :=
    (inclusion (step ν μ A R)).naturality _
  rw [changeSource,branch,branch,Category.assoc,Category.assoc,combine_separate_assoc,h,
    Category.assoc]

def changeTerm (a : (boxAt μ A R).Value) : (boxAt μ (nestedSubst ν μ A f) R).Value :=
  ⟨(lock ν).map f ≫ a.val, (substitute a ((lock ν).map f)).2.trans
    (name_subst μ A ((lock ν).map f)).symm⟩

theorem changeTerm_graph (a : (boxAt μ A R).Value) :
    graph ν _ (changeTerm ν μ A f R a) ≫ changeTarget ν μ A f R =
      f ≫ graph ν (boxAt μ A R) a := by
  apply (square ν _).hom_ext
  · rw [Category.assoc,changeTarget_snd,graph_coord,Category.assoc,graph_coord]
    exact (adj ν).homEquiv_naturality_left f a.val
  · rw [Category.assoc,changeTarget_fst,graph_projection_assoc,Category.assoc,graph_projection,
      Category.comp_id]

end Locked
end RSTT.Triangulated.Context
