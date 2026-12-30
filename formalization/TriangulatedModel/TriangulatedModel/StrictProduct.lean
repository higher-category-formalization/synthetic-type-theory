import TriangulatedModel.StrictBox

/-!
# Functions of an annotated variable in strict worlds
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

variable (G : World.{u}) (A : Fam G.lock) (C : Fam (G.scope A))

abbrev product := Locked.pi .flat (G.opened A) C

abbrev abstraction (v : C.Value) : (G.product A C).Value :=
  Locked.lam .flat (G.opened A) C v

abbrev body (v : (G.product A C).Value) : C.Value :=
  Locked.body .flat (G.opened A) C v

theorem beta (v : C.Value) : G.body A C (G.abstraction A C v) = v :=
  Locked.beta _ _ _ _

theorem product_eta (v : (G.product A C).Value) : G.abstraction A C (G.body A C v) = v :=
  Locked.pi_eta _ _ _ _

open RowProducts
variable {D : World.{u}} (f : Arr D G)

theorem product_pull :
    D.product (A.pull (under f)) (C.pull (G.lift A f)) = (G.product A C).pull f :=
  congrArg (Family.mk (Locked.functions .flat A.d C.d))
    (congrArg (fun t => Over.Hom.left t)
      ((adjoint (Locked.argument .flat A.d)).homEquiv_naturality_left (G.nameChange A f) C.name))

theorem abstraction_pull (v : C.Value) :
    (D.abstraction (A.pull (under f)) (C.pull (G.lift A f)) (substitute v (G.lift A f))).val =
      f ≫ (G.abstraction A C v).val :=
  congrArg (fun t => Over.Hom.left t)
    ((adjoint (Locked.argument .flat A.d)).homEquiv_naturality_left (G.nameChange A f) v.val)

end World
end StrictFlat
end Context
end RSTT.Triangulated
