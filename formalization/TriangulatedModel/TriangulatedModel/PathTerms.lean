import TriangulatedModel.ElimStability
import TriangulatedModel.StablePaths
import TriangulatedModel.Contraction

/-! # Identity introduction, computation, and path induction

The family of all paths of a fixed local display has the same parameter
object as that display. The two endpoints and the path are represented
together by its total space. The branch context is the original
comprehension. The elimination law includes arbitrary changes of context.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace Display
variable (D : Display.{u})

def paths : Display.{u} where
  V := D.V
  E := Identity.Path D.p
  p := Contracts.src D.p ≫ D.p
  fib := by
    have := (mem_trivialFibrations_iff _).mp (Contracts.src_trivial D.p) |>.1
    infer_instance

def diagonal : Rule D.paths where
  E := D.E
  p := D.p
  fib := D.fib
  i := Identity.refl D.p
  over := by
    change Identity.refl D.p ≫ (Identity.eval D.p ≫ Identity.left D.p) ≫ D.p = D.p
    rw [← Category.assoc,← Category.assoc,Identity.refl_over,Identity.diagonal_left,Category.id_comp]
  acyclic := Identity.refl_trivial D.p

end Display

namespace Family
variable {Γ Δ : Cubes.{u}} (A : Family Γ)

abbrev paths : Family Γ := ⟨A.d.paths,A.name⟩
abbrev diagonal : A.total ⟶ A.paths.total := A.paths.start A.d.diagonal

def refl (a : A.Value) : (A.identity a a).Value :=
  ⟨a.val ≫ Identity.refl A.d.p,by
    change (_ ≫ _) ≫ Identity.eval A.d.p = pullback.lift _ _ _
    rw [Category.assoc,Identity.refl_over]
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,Category.comp_id]
    · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,Category.comp_id]⟩

theorem refl_pull (a : A.Value) (f : Δ ⟶ Γ) :
    ((A.pull f).refl (substitute a f)).val = f ≫ (A.refl a).val := Category.assoc _ _ _

variable (a b : A.Value) (t : (A.identity a b).Value)

theorem path_left : t.val ≫ Identity.eval A.d.p ≫ Identity.left A.d.p = a.val :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Identity.left A.d.p) t.2).trans
    (pullback.lift_fst _ _ _))

theorem path_right : t.val ≫ Identity.eval A.d.p ≫ Identity.right A.d.p = b.val :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Identity.right A.d.p) t.2).trans
    (pullback.lift_snd _ _ _))

def specialize : Γ ⟶ A.paths.total :=
  pullback.lift (𝟙 Γ) t.val (by
    change 𝟙 _ ≫ A.name = t.val ≫ (Identity.eval A.d.p ≫ Identity.left A.d.p) ≫ A.d.p
    rw [Category.id_comp,← Category.assoc,path_left,a.2])

theorem specialize_refl :
    A.specialize a a (A.refl a) = A.graph a ≫ A.diagonal := by
  apply A.paths.square.hom_ext
  · have k : A.diagonal ≫ A.paths.coord = A.coord ≫ Identity.refl A.d.p :=
      A.paths.start_snd A.d.diagonal
    rw [Category.assoc,k,graph_coord_assoc]
    exact pullback.lift_snd _ _ _
  · have k : A.diagonal ≫ A.paths.projection = A.projection := A.paths.start_fst A.d.diagonal
    rw [Category.assoc,k,graph_projection]
    exact pullback.lift_fst _ _ _

variable (M : Family A.paths.total) (d : (M.pull A.diagonal).Value)

def J : M.Value := A.paths.eliminate A.d.diagonal M d

theorem J_beta : substitute (A.J M d) A.diagonal = d :=
  A.paths.eliminate_beta A.d.diagonal M d

theorem J_pull (f : Δ ⟶ Γ) :
    (A.pull f).J (M.pull (A.paths.lift f)) (A.paths.branchPull A.d.diagonal M d f) =
      substitute (A.J M d) (A.paths.lift f) :=
  A.paths.eliminate_pull A.d.diagonal M d f

def inductAt : (M.pull (A.specialize a b t)).Value := substitute (A.J M d) _

theorem inductAt_refl :
    (A.inductAt a a (A.refl a) M d).val = A.graph a ≫ d.val := by
  change A.specialize a a (A.refl a) ≫ (A.J M d).val = _
  have e : A.diagonal ≫ (A.J M d).val = d.val := congrArg Subtype.val (A.J_beta M d)
  rw [specialize_refl,Category.assoc,e]

end Family
end RSTT.Triangulated.Context
