import TriangulatedModel.BranchPair
import TriangulatedModel.Functions

/-! # Action on functions under a mode

Evaluate on the newest variable, transpose to the marked context,
and extend over the replacement of the input display. A universal
choice of the extension makes the action compatible with substitution.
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



open RSTT.LICS
namespace Context.Locked
open ModeAction


namespace Mapping
open Universe.Split
variable {Γ Δ : Cubes.{u}} (μ : Mode) (A B : Family ((lock μ).obj Γ))
    (P : Factor μ A) (Q : Factor μ B)

abbrev fn := A.pi (B.pull A.projection)

def bind : (lock μ).obj (total μ A) ⟶ A.total :=
  A.pair ((lock μ).map (projection μ A)) (newest μ A)

@[reassoc] theorem bind_projection :
    bind μ A ≫ A.projection = (lock μ).map (projection μ A) :=
  A.pair_projection _ _

@[reassoc] theorem bind_coord : bind μ A ≫ A.coord = (newest μ A).val :=
  A.pair_coord _ _

@[reassoc] theorem bind_graph (x : A.Value) :
    (lock μ).map (graph μ A x) ≫ bind μ A = A.graph x := by
  apply A.square.hom_ext
  · rw [Category.assoc,bind_coord,graph_newest,Family.graph_coord]
  · rw [Category.assoc,bind_projection,← Functor.map_comp,graph_projection,
      CategoryTheory.Functor.map_id,Family.graph_projection]

@[reassoc] theorem bind_lift (k : Δ ⟶ Γ) :
    (lock μ).map (lift μ A k) ≫ bind μ A =
      bind μ (subst μ A k) ≫ A.lift ((lock μ).map k) := by
  apply A.square.hom_ext
  · rw [Category.assoc,Category.assoc,bind_coord,Family.lift_coord,lift_newest]
    exact (bind_coord _ _).symm
  · rw [Category.assoc,Category.assoc,bind_projection,Family.lift_projection,← Functor.map_comp,
      lift_projection,Functor.map_comp]
    exact (bind_projection_assoc _ _ _).symm

variable (f : (fn μ A B).Value)

abbrev target := boxAt μ B Q
abbrev domain := boxAt μ A P
abbrev output := (target μ B Q).pull (domain μ A P).projection
abbrev mapped := (domain μ A P).pi (output μ A B P Q)

def introduced : total μ A ⟶ (target μ B Q).d.E :=
  (adj μ).homEquiv _ _ (bind μ A ≫ (A.body _ f).val) ≫ Q.i.left

theorem introduced_name :
    introduced μ A B Q f ≫ (target μ B Q).d.p = projection μ A ≫ name μ B := by
  change (_ ≫ Q.i.left) ≫ Q.q.hom = _
  rw [Category.assoc,Over.w]
  change _ ≫ (read μ).map B.d.p = _
  rw [← Adjunction.homEquiv_naturality_right,Category.assoc]
  have e : (A.body _ f).val ≫ B.d.p = A.projection ≫ B.name := (A.body _ f).2
  rw [e,bind_projection_assoc,Adjunction.homEquiv_naturality_left]

theorem square :
    CommSq (introduced μ A B Q f) (promote μ A P) (target μ B Q).d.p
      (output μ A B P Q).name :=
  ⟨(introduced_name μ A B Q f).trans (promote_fst_assoc μ A P _).symm⟩

theorem trivial (z : Over ((read μ).obj A.d.V)) :
    trivialCofibrations _ ((RowProducts.inclusion P.i).app z) :=
  Universe.Split.trivial P.i z ((stable μ).rows _ (fun j => Rows.component _ A.d.fib j))
    (Universe.Split.row_q P)

def body : (output μ A B P Q).Value :=
  ⟨RowProducts.solve P.i (target μ B Q).d.p (x := Over.mk (name μ A))
     (square μ A B P Q f) (trivial μ A P),RowProducts.solve_bottom _ _ _ _⟩

theorem body_beta :
    promote μ A P ≫ (body μ A B P Q f).val = introduced μ A B Q f :=
  RowProducts.solve_top P.i (target μ B Q).d.p (x := Over.mk (name μ A))
    (square μ A B P Q f) (trivial μ A P)

def action : (mapped μ A B P Q).Value := (domain μ A P).lam _ (body μ A B P Q f)

theorem action_beta (x : A.Value) :
    ((domain μ A P).app _ (action μ A B P Q f) (introAt μ A P x)).val =
      (adj μ).homEquiv _ _ (A.app _ f x).val ≫ Q.i.left := by
  rw [action,Family.app_beta]
  change (boxAt μ A P).graph _ ≫ (body μ A B P Q f).val = _
  rw [← graph_promote,Category.assoc,body_beta,introduced,← Category.assoc,
    ← Adjunction.homEquiv_naturality_left,bind_graph_assoc]
  rfl

end Mapping
end Context.Locked
end RSTT.Triangulated
