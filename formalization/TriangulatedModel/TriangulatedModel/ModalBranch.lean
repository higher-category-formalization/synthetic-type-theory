import TriangulatedModel.ModalPi
import TriangulatedModel.RowExtension

/-!
# The two contexts of modal elimination

A branch is over a single variable marked by the composite mode. The
motive lies over a variable marked by the outer mode at the inner boxed
type. The isomorphism below converts the composite variable into two
successive right adjoints. The step between the contexts then inserts
the replacement of the inner display.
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

abbrev combined := A.pull ((compLock ν μ).inv.app Γ)
abbrev source := total (ν ⋆ μ) (combined ν μ A)
abbrev first := projection (ν ⋆ μ) (combined ν μ A)
abbrev second := coord (ν ⋆ μ) (combined ν μ A)
abbrev base := (adj ν).homEquiv Γ _ (name μ A)
abbrev input := Modal.over (read ν) (argument μ A.d)
abbrev nested := (tensor (input ν μ A)).obj (Over.mk (base ν μ A))
abbrev fst : nested ν μ A ⟶ Γ := pullback.fst _ _
abbrev snd : nested ν μ A ⟶ (read ν).obj ((read μ).obj A.d.E) := pullback.snd _ _

theorem input_over :
    snd ν μ A ≫ (read ν).map ((read μ).map A.d.p) = fst ν μ A ≫ base ν μ A :=
  pullback.condition.symm

theorem combine_name :
    name (ν ⋆ μ) (combined ν μ A) = base ν μ A ≫ (compose ν μ).hom.app A.d.V :=
  transpose_comp ν μ A.name

def combine : nested ν μ A ⟶ source ν μ A :=
  pullback.lift (fst ν μ A) (snd ν μ A ≫ (compose ν μ).hom.app A.d.E) (by
    change _ ≫ name (ν ⋆ μ) (combined ν μ A) = _ ≫ (read (ν ⋆ μ)).map A.d.p
    rw [combine_name,Category.assoc (snd ν μ A),← (compose ν μ).hom.naturality]
    change _ = snd ν μ A ≫ (read ν).map ((read μ).map A.d.p) ≫ _
    rw [← Category.assoc (snd ν μ A),input_over,Category.assoc])

def separate : source ν μ A ⟶ nested ν μ A :=
  pullback.lift (first ν μ A) (second ν μ A ≫ (compose ν μ).inv.app A.d.E) (by
    change _ ≫ base ν μ A = _ ≫ (read μ ⋙ read ν).map A.d.p
    rw [Category.assoc (second ν μ A),← (compose ν μ).inv.naturality,← Category.assoc]
    have e : second ν μ A ≫ (read (ν ⋆ μ)).map A.d.p =
        first ν μ A ≫ name (ν ⋆ μ) (combined ν μ A) := (square _ _).w
    rw [e,combine_name,Category.assoc,Category.assoc,Iso.hom_inv_id_app]
    exact congrArg (first ν μ A ≫ ·) (Category.comp_id (base ν μ A)).symm)

@[reassoc] theorem combine_first : combine ν μ A ≫ first ν μ A = fst ν μ A :=
  pullback.lift_fst _ _ _
@[reassoc] theorem combine_second :
    combine ν μ A ≫ second ν μ A = snd ν μ A ≫ (compose ν μ).hom.app A.d.E :=
  pullback.lift_snd _ _ _
@[reassoc] theorem separate_fst : separate ν μ A ≫ fst ν μ A = first ν μ A :=
  pullback.lift_fst _ _ _
@[reassoc] theorem separate_snd :
    separate ν μ A ≫ snd ν μ A = second ν μ A ≫ (compose ν μ).inv.app A.d.E :=
  pullback.lift_snd _ _ _

@[reassoc] theorem combine_separate : combine ν μ A ≫ separate ν μ A = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ fst ν μ A = _
    rw [Category.assoc,separate_fst,combine_first,Category.id_comp]
  · change _ ≫ snd ν μ A = _
    rw [Category.assoc,separate_snd,combine_second_assoc,Iso.hom_inv_id_app]
    exact (Category.comp_id (snd ν μ A)).trans (Category.id_comp _).symm

@[reassoc] theorem separate_combine : separate ν μ A ≫ combine ν μ A = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ first ν μ A = _
    rw [Category.assoc,combine_first,separate_fst,Category.id_comp]
  · change _ ≫ second ν μ A = _
    rw [Category.assoc,combine_second,separate_snd_assoc,Iso.inv_hom_id_app]
    exact (Category.comp_id (second ν μ A)).trans (Category.id_comp _).symm

def normalized : nested ν μ A ≅ source ν μ A :=
  ⟨combine ν μ A,separate ν μ A,combine_separate ν μ A,separate_combine ν μ A⟩

variable (R : Factor μ A)
abbrev target := total ν (boxAt μ A R)
abbrev step : input ν μ A ⟶ argument ν (boxed μ A.d R) := Modal.step (read ν) R.i
abbrev enter : nested ν μ A ⟶ target ν μ A R :=
  (inclusion (step ν μ A R)).app (Over.mk (base ν μ A))

theorem step_trivial (z : Over ((read ν).obj ((read μ).obj A.d.V))) :
    trivialCofibrations _ ((inclusion (step ν μ A R)).app z) :=
  Modal.stable_step (stable ν) R.i ((stable μ).rows _ (fun j => Rows.component _ A.d.fib j))
    (Universe.Split.row_q R) z

abbrev branch := separate ν μ A ≫ enter ν μ A R

@[reassoc] theorem branch_projection :
    branch ν μ A R ≫ projection ν (boxAt μ A R) = first ν μ A := by
  have e : enter ν μ A R ≫ projection ν (boxAt μ A R) = fst ν μ A :=
    Universe.Split.act_first _ _
  rw [branch,Category.assoc,e,separate_fst]

@[reassoc] theorem branch_coord :
    branch ν μ A R ≫ coord ν (boxAt μ A R) =
      second ν μ A ≫ (compose ν μ).inv.app A.d.E ≫ (read ν).map R.i.left := by
  have e : enter ν μ A R ≫ coord ν (boxAt μ A R) = snd ν μ A ≫ (read ν).map R.i.left :=
    Universe.Split.act_second _ _
  rw [branch,Category.assoc,e,separate_snd_assoc]

abbrev joint (a : A.Value) := substitute a ((compLock ν μ).inv.app Γ)
abbrev introGraph (a : A.Value) := graph (ν ⋆ μ) (combined ν μ A) (joint ν μ A a)

theorem branch_graph (a : A.Value) :
    introGraph ν μ A a ≫ branch ν μ A R =
      graph ν (boxAt μ A R) (introAt μ A R a) := by
  apply (square ν _).hom_ext
  · rw [Category.assoc,branch_coord,graph_coord]
    have e : introGraph ν μ A a ≫ second ν μ A =
        (adj ν).homEquiv _ _ ((adj μ).homEquiv _ _ a.val) ≫ (compose ν μ).hom.app A.d.E :=
      (graph_coord _ _ _).trans (transpose_comp ν μ a.val)
    rw [← Category.assoc,e,Category.assoc,Iso.hom_inv_id_app_assoc]
    exact ((adj ν).homEquiv_naturality_right _ _).symm
  · rw [Category.assoc,branch_projection,graph_projection]
    exact (graph_projection _ _ _).symm

end Locked
end RSTT.Triangulated.Context
