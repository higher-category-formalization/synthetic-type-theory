import TriangulatedModel.PresentedFunction

/-! # Terms and changes of base for presented arrows -/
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
open Universe.Split
variable {Γ Δ : Cubes.{u}} {A B : Family Γ} {S T : Over Γ}

namespace Presents
variable (a : Presents A S) (b : Presents B T) (f : S ⟶ T)

def result : (B.pull A.projection).Value :=
  ⟨a.toTotal.inv ≫ f.left ≫ b.coord,by
    change _ ≫ B.d.p = A.projection ≫ B.name
    rw [Category.assoc,Category.assoc,b.square.w,← Category.assoc f.left,Over.w,
      ← a.projection,Category.assoc,a.toTotal.inv_hom_id_assoc]⟩

def term : (arrow A B).Value := A.lam _ (a.result b f)

@[reassoc] theorem term_beta :
    a.toTotal.hom ≫ (A.body _ (a.term b f)).val = f.left ≫ b.coord := by
  rw [term,Family.beta]
  exact a.toTotal.hom_inv_id_assoc _

theorem apply (x : A.Value) :
    (A.app _ (a.term b f) x).val = A.graph x ≫ a.toTotal.inv ≫ f.left ≫ b.coord := by
  rw [term,Family.app_beta]
  rfl

end Presents

namespace Arrow
variable (A B : Family Γ) (k : Δ ⟶ Γ)

private theorem name_eq (D F : Display.{u}) (m n : Γ ⟶ D.V)
    (x y : Γ ⟶ F.V) (a : m = n) (b : x = y) :
    (arrow (Family.mk D m) (Family.mk F x)).name =
      (arrow (Family.mk D n) (Family.mk F y)).name := by subst n;subst y;rfl

private theorem encode_eq (D : Display.{u}) (m n : A.total ⟶ D.V) (h : m = n) :
    A.encode (Family.mk D m) = A.encode (Family.mk D n) := by subst n;rfl

theorem arrow_pull :
    (arrow (A.pull k) (B.pull k)).name = k ≫ (arrow A B).name :=
  (encode_eq (A.pull k) B.d _ _ (A.lift_projection_assoc k B.name).symm).trans
    (A.encode_pull (B.pull A.projection) k)

theorem change (s : Δ ⟶ A.d.V) (t : Δ ⟶ B.d.V)
    (u : s = k ≫ A.name) (v : t = k ≫ B.name) :
    (arrow (Family.mk A.d s) (Family.mk B.d t)).name = k ≫ (arrow A B).name :=
  (name_eq _ _ _ _ _ _ u v).trans (arrow_pull _ _ _)

end Arrow
end Context
end RSTT.Triangulated
