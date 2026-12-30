import TriangulatedModel.FunctionPathChange
import TriangulatedModel.ModalMapChange
import TriangulatedModel.PresentedArrow

/-! # Substituting a split arrow into a path -/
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


namespace Context.FunctionPath
variable {Γ Δ : Cubes.{u}} (A B : Family Γ) (f : (arrow A B).Value)


def replace (k : Δ ⟶ Γ) : (arrow (A.pull k) (B.pull k)).Value :=
  ⟨k ≫ f.val,by
    change _ ≫ (arrow A B).d.p = _
    rw [Category.assoc,f.2]
    exact (Arrow.arrow_pull A B k).symm⟩

theorem body_change (k : Δ ⟶ Γ) :
    ((A.pull k).body _ (replace A B f k)).val = A.lift k ≫ (A.body _ f).val :=
  Locked.Mapping.read_change .plain A B f k (replace A B f k) rfl

variable (x y : A.Value) (p : (A.identity x y).Value)

abbrev ap := A.ap B (A.body _ f) x y p

theorem change (k : Δ ⟶ Γ) :
    (ap (A.pull k) (B.pull k) (replace A B f k) (substitute x k) (substitute y k)
      (A.pathChange x k y p)).val = k ≫ (ap A B f x y p).val :=
  A.ap_pull B (A.body _ f) x y p k ((A.pull k).body _ (replace A B f k)) (body_change A B f k)

end Context.FunctionPath
end RSTT.Triangulated
