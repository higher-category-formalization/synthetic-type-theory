import TriangulatedModel.BranchPair
import TriangulatedModel.ModeCoherence
import LICSModes.Contexts

/-!
# Interpreted LICS contexts

Lookup uses the accessibility rule of the syntactic context itself.
A valuation includes all future lock suffixes. Moving to a stronger
suffix acts by the corresponding key, even when an intervening
declaration was made under a different lock.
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
variable {l m n : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx l}
  {X Y Z : Cubes.{u}}

theorem Element.pull_comp (a : Element X) (f : Y ⟶ X) (g : Z ⟶ Y) :
    (a.pull f).pull g = a.pull (g ≫ f) :=
  congrArg (Element.mk a.d) (Category.assoc g f a.point).symm

theorem Element.pull_id (a : Element X) : a.pull (𝟙 _) = a :=
  congrArg (Element.mk a.d) (Category.id_comp _)

structure Scope (Γ : Ctx n) (X : Cubes.{u}) where
  lookup : ∀ (i : Fin n) (ρ : Mode), Γ.use i ρ → Element ((lock ρ).obj X)
  post : ∀ i {ρ τ : Mode} (h : Cell ρ τ) (u : Γ.use i ρ),
    (lookup i ρ u).pull ((key h).app X) = lookup i τ (Γ.post i h u)

namespace Scope

def empty : Scope Ctx.empty (⊤_ Cubes.{u}) where
  lookup i := Fin.elim0 i
  post i := Fin.elim0 i

def sub (D : Scope Γ X) (f : Y ⟶ X) : Scope Γ Y where
  lookup i ρ h := (D.lookup i ρ h).pull ((lock ρ).map f)
  post i ρ τ h e := by
    rw [Element.pull_comp,← (key h).naturality,← Element.pull_comp,D.post]

theorem sub_id (D : Scope Γ X) : D.sub (𝟙 _) = D := by
  cases D with
  | mk f h =>
    unfold sub
    congr 1
    funext i ρ e
    simp only [CategoryTheory.Functor.map_id,Element.pull_id]

theorem sub_comp (D : Scope Γ X) (f : Y ⟶ X) (g : Z ⟶ Y) :
    (D.sub f).sub g = D.sub (g ≫ f) := by
  unfold sub
  congr 1
  funext i ρ e
  rw [Element.pull_comp,CategoryTheory.Functor.map_comp]

theorem post_right {ρ τ : Mode} (h : Cell ρ τ) (μ : Mode) (X : Cubes.{u}) :
    (key h).app ((lock μ).obj X) ≫ (compLock μ ρ).hom.app X =
      (compLock μ τ).hom.app X ≫ (key (Mode.horiz (Mode.refl μ) h)).app X := by
  have e := NatTrans.congr_app (key_horiz (Mode.refl μ) h) X
  rw [key_id] at e
  simpa only [NatTrans.comp_app,CategoryTheory.Functor.whiskerRight_app,
    CategoryTheory.Functor.whiskerLeft_app,NatTrans.id_app,CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.comp_obj,Category.id_comp] using e.symm

def locked (D : Scope Γ X) (μ : Mode) : Scope (Γ.lock μ) ((lock μ).obj X) where
  lookup i ρ h := (D.lookup i (μ ⋆ ρ) h).pull ((compLock μ ρ).hom.app X)
  post i ρ τ h e := by
    rw [Element.pull_comp,post_right,← Element.pull_comp,D.post]

variable (D : Scope Γ X) (μ : Mode) (a : Expr n) (A : Family ((lock μ).obj X))

def last (ρ : Mode) (h : Cell μ ρ) : Element ((lock ρ).obj (Locked.total μ A)) :=
  ⟨A.d,(Locked.access μ A h).val⟩

theorem last_post {ρ τ : Mode} (h : Cell ρ τ) (e : Cell μ ρ) :
    (last μ A ρ e).pull ((key h).app _) = last μ A τ (Mode.trans e h) := by
  apply congrArg (Element.mk A.d)
  change (key h).app _ ≫ (key e).app _ ≫ (Locked.newest μ A).val =
    (key (Mode.trans e h)).app _ ≫ (Locked.newest μ A).val
  rw [key_comp e h,NatTrans.comp_app,Category.assoc]

def snoc : Scope (Γ.snoc μ a) (Locked.total μ A) where
  lookup i := by
    cases i using Fin.cases with
    | zero => exact last μ A
    | succ i => exact (D.sub (Locked.projection μ A)).lookup i
  post i := by
    cases i using Fin.cases with
    | zero => exact fun {_ _} => last_post μ A
    | succ i => exact fun {_ _} => (D.sub (Locked.projection μ A)).post i

theorem snoc_zero (ρ : Mode) (h : Cell μ ρ) :
    (D.snoc μ a A).lookup 0 ρ h = last μ A ρ h := rfl

theorem snoc_succ (i : Fin n) (ρ : Mode) (h : Γ.use i ρ) :
    (D.snoc μ a A).lookup i.succ ρ h =
      (D.lookup i ρ h).pull ((lock ρ).map (Locked.projection μ A)) := rfl

end Scope
end RSTT.Triangulated.Context
