import TriangulatedModel.TinyPresent
import TriangulatedModel.ModeCoherence

/-!
# The repeated flat lock in the source of the tiny comparison

The representing type interpreted inside an existing flat lock
agrees with the first coordinate of the paired display.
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

namespace Context.A8
open Crisp Universe.Split
variable {Γ Δ : Cubes.{u+1}}

open ModeAction

abbrev twice (Γ : Cubes.{u+1}) : shapeLock.obj (shapeLock.obj Γ) ⟶ shapeLock.obj Γ :=
  (compLock .flat .flat).hom.app Γ

theorem cancel (Γ : Cubes.{u+1}) :
    unlock (shapeLock.obj Γ) ≫ twice Γ = 𝟙 _ := by
  have h : Functor.whiskerLeft (lock.{u+1} .flat) (key Locked.accessFlat) ≫
      (compLock .flat .flat).hom = 𝟙 (lock .flat) :=
    lock_thin (LICS.Mode.refl .flat) _ _
  exact NatTrans.congr_app h Γ

variable (a b : (universeType (shapeLock.obj Γ)).Value)
abbrev again := Context.change a (twice Γ)

theorem repeat_name :
    parameter (again a) = constant.map (point.map a.val) := by
  have h : constant.map (point.map (twice Γ)) = twice Γ := by
    have v : ∀ (X : Cubes.{u+1}), RSTT.Triangulated.counit.app (shapeLock.obj X) = 𝟙 _ := by
      intro X
      ext Y : 2
      exact Category.id_comp _
    have w := RSTT.Triangulated.counit.naturality (twice Γ)
    rw [v,v,Category.comp_id,Category.id_comp] at w
    exact w
  change unlock (shapeLock.obj Γ) ≫ constant.map (point.map (twice Γ ≫ a.val)) = _
  rw [point.map_comp,constant.map_comp,h,← Category.assoc,cancel,Category.id_comp]

theorem first_name :
    (repr (again a)).name = params a b ≫ firstRep.name := by
  change parameter (again a) = Generic.parameter a b ≫ constant.map Generic.first
  rw [repeat_name,Generic.parameter,← Functor.map_comp,Generic.first,Limits.prod.lift_fst]

theorem weakened_source :
    (arrow (decode b) (repr (again a))).name = params a b ≫ (arrow second firstRep).name :=
  Arrow.change second firstRep (params a b) _ _ (Generic.right a b).symm (first_name a b)

theorem weakened_target :
    (arrow (pow (decode b)) (decode a)).name = params a b ≫ (arrow (pow second) first).name :=
  Arrow.change (pow second) first (params a b) _ _
    (Arrow.change (A2.I _) second (params a b) _ _
      (terminalIsTerminal.hom_ext _ _) (Generic.right a b).symm) (Generic.left a b).symm

end Context.A8
end RSTT.Triangulated
