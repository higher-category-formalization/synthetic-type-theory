import TriangulatedModel.NamedCounit

/-! # The interval representation and its counit in a variable context -/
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

namespace Context.A8
open Crisp Universe.Split
variable {Γ Δ : Cubes.{u+1}}

open ModeAction
variable (a : (universeType (shapeLock.obj Γ)).Value) (k : Δ ⟶ Γ)

abbrev unlock (Γ : Cubes.{u+1}) : Γ ⟶ shapeLock.obj Γ := (key Locked.accessFlat).app Γ

def parameter : Γ ⟶ base.{u} := unlock Γ ≫ constant.map (point.map a.val)

theorem parameter_change :
    parameter (Context.change a (shapeLock.map k)) = k ≫ parameter a := by
  change unlock Δ ≫ constant.map (point.map (shapeLock.map k ≫ a.val)) =
    k ≫ unlock Γ ≫ constant.map (point.map a.val)
  have h : k ≫ unlock Γ = unlock Δ ≫ shapeLock.map k :=
    (key Locked.accessFlat).naturality k
  rw [point.map_comp,constant.map_comp,← Category.assoc k,h,Category.assoc]
  rfl

abbrev repr : Family Γ := ⟨display,parameter a⟩
abbrev recv := Locked.unlocked (decode a)
abbrev epsType := arrow (pow (repr a)) (recv a)

theorem recv_name :
    (recv a).name = parameter a ≫ received.name := by
  change unlock Γ ≫ a.val = (unlock Γ ≫ constant.map (point.map a.val)) ≫ Generic.principal
  rw [Category.assoc,Generic.name]

theorem eps_name :
    (epsType a).name = parameter a ≫ (arrow (pow representative) received).name :=
  Arrow.change (pow representative) received _ _ _
    (Arrow.change (A2.I _) representative (parameter a) _ _
      (terminalIsTerminal.hom_ext _ _) (Category.comp_id _).symm) (recv_name a)

def eps : (epsType a).Value :=
  ⟨parameter a ≫ counit.val,by
    rw [Category.assoc]
    exact (congrArg (parameter a ≫ ·) counit.2).trans (eps_name a).symm⟩

theorem repr_code :
    (repr a).classify small = Context.change (Generic.choose 1 a) (unlock Γ) :=
  Subtype.ext (Category.assoc (unlock Γ) (constant.map (point.map a.val)) (display.name small))

theorem repr_change :
    repr (Context.change a (shapeLock.map k)) = (repr a).pull k := by
  exact congrArg (Family.mk display) (parameter_change a k)

theorem repr_code_change :
    (repr (Context.change a (shapeLock.map k))).classify small =
      Context.change ((repr a).classify small) k := by
  exact Subtype.ext ((congrArg (· ≫ display.name small) (parameter_change a k)).trans
    (Category.assoc k (parameter a) (display.name small)))

theorem eps_change :
    (eps (Context.change a (shapeLock.map k))).val = k ≫ (eps a).val := by
  change parameter _ ≫ counit.val = k ≫ parameter a ≫ counit.val
  rw [parameter_change,Category.assoc]

end Context.A8
end RSTT.Triangulated
