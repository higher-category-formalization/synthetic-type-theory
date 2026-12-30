import TriangulatedModel.StrictNested

/-!
# Dependent elimination under the flat annotation

The source context has a single flat variable. A second
introduction on the display is transported across the
comparison of consecutive transposes.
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


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RowProducts
variable (G : World.{u}) (A : Fam G.lock) (R : G.Factor A)

theorem step_trivial (z : Over ((read .flat).obj ((read .flat).obj A.d.V))) :
    trivialCofibrations _ ((inclusion (G.step A R)).app z) :=
  Modal.stable_step (stable .flat) R.i
    ((stable .flat).rows _ (fun j => Rows.component _ A.d.fib j)) (Universe.Split.row_q R) z

def includeLocked : Arr (G.scope A) (G.scope (G.lock.boxTy A R)) :=
  G.separate A ≫ G.enter A R

theorem forget_includeLocked :
    G.includeLocked A R ≫ G.pop (G.lock.boxTy A R) = G.pop A := by
  have e : G.enter A R ≫ G.pop (G.lock.boxTy A R) = G.fst A :=
    Universe.Split.act_first _ _
  rw [includeLocked,Category.assoc,e,separate_fst]

variable (C : Fam (G.scope (G.lock.boxTy A R))) (b : (C.pull (G.includeLocked A R)).Value)

theorem problem : CommSq (G.combine A ≫ b.val) (G.enter A R) C.d.p C.name := by
  constructor
  have e : b.val ≫ C.d.p = G.includeLocked A R ≫ C.name := b.2
  rw [Category.assoc,e,includeLocked,Category.assoc,combine_separate_assoc]

def recLocked : C.Value :=
  ⟨solve (G.step A R) C.d.p (x := G.nestedBase A) (a := G.combine A ≫ b.val)
      (c := C.name) (G.problem A R C b) (G.step_trivial A R),
    solve_bottom (G.step A R) C.d.p (x := G.nestedBase A) (a := G.combine A ≫ b.val)
      (c := C.name) (G.problem A R C b) (G.step_trivial A R)⟩

theorem recLocked_beta :
    substitute (G.recLocked A R C b) (G.includeLocked A R) = b := by
  have e : G.enter A R ≫ (G.recLocked A R C b).val = G.combine A ≫ b.val :=
    solve_top (G.step A R) C.d.p (x := G.nestedBase A) (a := G.combine A ≫ b.val)
      (c := C.name) (G.problem A R C b) (G.step_trivial A R)
  apply Subtype.ext
  change G.includeLocked A R ≫ (G.recLocked A R C b).val = b.val
  exact (Category.assoc (G.separate A) (G.enter A R) _).trans
    ((congrArg (G.separate A ≫ ·) e).trans (G.separate_combine_assoc A b.val))

end World
end StrictFlat
end Context
end RSTT.Triangulated
