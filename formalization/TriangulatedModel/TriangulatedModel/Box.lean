import TriangulatedModel.Locked

/-!
# Modal types, terms and their context maps

The factorization belongs to the local universe of A and stays fixed
during substitution. The input to the introduction rule is a term in
the locked context. Its adjoint transpose classifies a section of the
annotated extension.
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

open ModeAction
namespace Locked
variable {Γ Δ : Cubes.{u}} (μ : Mode) (A : Family ((lock μ).obj Γ))

def graph (a : A.Value) : Γ ⟶ total μ A :=
  pullback.lift (𝟙 _) ((adj μ).homEquiv Γ A.d.E a.val) (by
    rw [Category.id_comp, ← Adjunction.homEquiv_naturality_right,a.2])

@[reassoc] theorem graph_projection (a : A.Value) :
    graph μ A a ≫ projection μ A = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc] theorem graph_coord (a : A.Value) :
    graph μ A a ≫ coord μ A = (adj μ).homEquiv Γ A.d.E a.val := pullback.lift_snd _ _ _

@[reassoc] theorem graph_newest (a : A.Value) :
    (lock μ).map (graph μ A a) ≫ (newest μ A).val = a.val := by
  change _ ≫ ((adj μ).homEquiv _ _).symm (coord μ A) = _
  rw [← Adjunction.homEquiv_naturality_left_symm,graph_coord,Equiv.symm_apply_apply]

theorem graph_lift (a : A.Value) (f : Δ ⟶ Γ) :
    graph μ (subst μ A f) (substitute a ((lock μ).map f)) ≫ lift μ A f = f ≫ graph μ A a := by
  apply (square μ A).hom_ext
  · rw [Category.assoc,lift_coord,graph_coord,Category.assoc,graph_coord]
    exact (adj μ).homEquiv_naturality_left f a.val
  · rw [Category.assoc,lift_projection,graph_projection_assoc,Category.assoc,graph_projection,
      Category.comp_id]

abbrev Factor := Universe.Split.Replacement (Over.mk ((read μ).map A.d.p))

def boxed (D : Display.{u})
    (R : Universe.Split.Replacement (Over.mk ((read μ).map D.p))) : Display.{u} :=
  ⟨_,_,R.q.hom,R.fib⟩

variable (R : Factor μ A)

def boxAt : Family Γ := ⟨boxed μ A.d R,name μ A⟩

def introAt (a : A.Value) : (boxAt μ A R).Value :=
  ⟨(adj μ).homEquiv Γ A.d.E a.val ≫ R.i.left,by
    change (_ ≫ _) ≫ R.q.hom = name μ A
    rw [Category.assoc,Over.w]
    change _ ≫ (read μ).map A.d.p = _
    rw [← Adjunction.homEquiv_naturality_right,a.2]⟩

theorem boxAt_subst (f : Δ ⟶ Γ) :
    boxAt μ (subst μ A f) R = (boxAt μ A R).pull f :=
  congrArg (Family.mk (boxed μ A.d R)) (name_subst μ A f)

theorem introAt_subst (a : A.Value) (f : Δ ⟶ Γ) :
    (introAt μ (subst μ A f) R (substitute a ((lock μ).map f))).val =
      f ≫ (introAt μ A R a).val := by
  change (adj μ).homEquiv Δ A.d.E ((lock μ).map f ≫ a.val) ≫ _ =
    f ≫ (adj μ).homEquiv Γ A.d.E a.val ≫ _
  rw [Adjunction.homEquiv_naturality_left,Category.assoc]

def promote : total μ A ⟶ (boxAt μ A R).total :=
  ((Universe.Split.act R.i).app (Over.mk (name μ A))).left

theorem promote_trivial : trivialCofibrations _ (promote μ A R) :=
  Universe.Split.trivial R.i _ ((stable μ).rows _ (fun j => Rows.component _ A.d.fib j))
    (Universe.Split.row_q R)

@[reassoc] theorem promote_fst :
    promote μ A R ≫ (boxAt μ A R).projection = projection μ A := Universe.Split.act_first _ _

@[reassoc] theorem promote_snd :
    promote μ A R ≫ (boxAt μ A R).coord = coord μ A ≫ R.i.left := Universe.Split.act_second _ _

theorem graph_promote (a : A.Value) :
    graph μ A a ≫ promote μ A R = (boxAt μ A R).graph (introAt μ A R a) := by
  apply (boxAt μ A R).square.hom_ext
  · rw [Category.assoc,promote_snd,graph_coord_assoc,Family.graph_coord]; rfl
  · rw [Category.assoc,promote_fst,graph_projection,Family.graph_projection]

abbrev box := boxAt μ A (Modal.factor (read μ) A.d.p)

abbrev intro (a : A.Value) : (box μ A).Value :=
  introAt μ A (Modal.factor (read μ) A.d.p) a

end Locked
end RSTT.Triangulated.Context
