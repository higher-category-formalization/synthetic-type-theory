import TriangulatedModel.Scope

/-!
# Renaming and keys on scopes

Semantic renaming records agreement of the two readings of every
accessible variable, in every future suffix. The constructors cover
all the structural operations in LICSModes.Contexts.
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
namespace Scope
variable {l m n : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx l}
  {X Y Z : Cubes.{u}} (G : Scope Γ X) (D : Scope Δ Y) (T : Scope Θ Z)
  {r : Ren m n} {s : Ren l m}

def Renames (e : RenOK Γ Δ r) (f : X ⟶ Y) : Prop :=
  ∀ i ρ (h : Δ.use i ρ), (D.lookup i ρ h).pull ((lock ρ).map f) = G.lookup (r i) ρ (e.use i ρ h)

theorem identity : G.Renames G (RenOK.ident Γ) (𝟙 _) := by
  intro i ρ h
  rw [CategoryTheory.Functor.map_id,Element.pull_id]
  rfl

theorem weakening (μ : Mode) (a : Expr n) (A : Family ((lock μ).obj X)) :
    (G.snoc μ a A).Renames G (RenOK.wk Γ μ a) (Locked.projection μ A) :=
  fun _ _ _ => rfl

variable {G D T} {e : RenOK Γ Δ r} {d : RenOK Δ Θ s} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Renames.comp (u : G.Renames D e f) (v : D.Renames T d g) :
    G.Renames T (e.comp d) (f ≫ g) := by
  intro i ρ h
  rw [CategoryTheory.Functor.map_comp,← Element.pull_comp,v,u]; rfl

theorem Renames.locked (u : G.Renames D e f) (μ : Mode) :
    (G.locked μ).Renames (D.locked μ) (e.lock μ) ((lock μ).map f) := by
  intro i ρ h
  change ((D.lookup i (μ ⋆ ρ) h).pull ((compLock μ ρ).hom.app Y)).pull
    ((lock μ ⋙ lock ρ).map f) = _
  rw [Element.pull_comp,(compLock μ ρ).hom.naturality,← Element.pull_comp,u]
  rfl

theorem Renames.up (u : G.Renames D e f) (μ : Mode) (a : Expr m)
    (A : Family ((lock μ).obj Y)) :
    (G.snoc μ (a.ren r) (Locked.subst μ A f)).Renames
      (D.snoc μ a A) (e.up μ a) (Locked.lift μ A f) := by
  intro i ρ h
  cases i using Fin.cases with
  | zero => exact congrArg (Element.mk A.d) (Locked.access_subst μ A h f)
  | succ i =>
    have k : Δ.use i ρ := h
    change ((D.lookup i ρ k).pull ((lock ρ).map (Locked.projection μ A))).pull _ = _
    rw [Element.pull_comp,← CategoryTheory.Functor.map_comp,Locked.lift_projection,
      CategoryTheory.Functor.map_comp,← Element.pull_comp,u]
    rfl

theorem post_left {μ ν : Mode} (h : Cell μ ν) (ρ : Mode) (X : Cubes.{u}) :
    (lock ρ).map ((key h).app X) ≫ (compLock μ ρ).hom.app X =
      (compLock ν ρ).hom.app X ≫ (key (Mode.horiz h (Mode.refl ρ))).app X := by
  have e := NatTrans.congr_app (key_horiz h (Mode.refl ρ)) X
  rw [key_id] at e
  simpa only [NatTrans.comp_app,CategoryTheory.Functor.whiskerRight_app,
    CategoryTheory.Functor.whiskerLeft_app,NatTrans.id_app,CategoryTheory.Functor.comp_obj,
    Category.id_comp] using e.symm

theorem key_renames (G : Scope Γ X) {μ ν : Mode} (h : Cell μ ν) :
    (G.locked ν).Renames (G.locked μ) (RenOK.key Γ h) ((key h).app X) := by
  intro i ρ e
  change ((G.lookup i (μ ⋆ ρ) e).pull ((compLock μ ρ).hom.app X)).pull _ = _
  rw [Element.pull_comp,post_left,← Element.pull_comp,G.post]
  rfl

theorem key_exchange {μ ν : Mode} (h : Cell μ ν) (f : X ⟶ Y) :
    (lock ν).map f ≫ (key h).app Y = (key h).app X ≫ (lock μ).map f :=
  (key h).naturality f

end Scope
end RSTT.Triangulated.Context
