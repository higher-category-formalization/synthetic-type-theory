import TriangulatedModel.ModalSyntax

/-!
# Variable action of interpreted substitutions

For every accessible index of a target context, the raw tuple entry
is elaborated by pulling the target variable back under its lock. For
a pair this is the assigned term under the given key at zero, and the
old assignment at a successor.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

open ModeAction
namespace Scope
variable {m n : Nat} {Γ : Ctx n} {Δ : Ctx m}
  {X Y : Cubes.{u}} {G : Scope Γ X} {D : Scope Δ Y}
  {μ ν : Mode} {s : Subst m n} {f : X ⟶ Y}

abbrev Reads (G : Scope Γ X) (x a : Expr n) (t : Element X) :=
  Elab (.tm G x a t.type ⟨t.point,rfl⟩)

theorem reads_iff {x a : Expr n} {A : Family X} (t : A.Value) :
    Reads G x a ⟨A.d,t.val⟩ ↔ Elab (.tm G x a A t) := by
  obtain ⟨U,u⟩ := A
  obtain ⟨z,e⟩ := t
  change X ⟶ U.E at z
  change z ≫ U.p = u at e
  subst u
  rfl

theorem use_locked {i : Fin n} {ρ : Mode} (h : Γ.use i ρ) :
    (Γ.lock ρ).use i .plain := by
  change Γ.use i (ρ ⋆ .plain)
  rwa [Mode.right]

theorem entry_locked (G : Scope Γ X) (i : Fin n) (ρ : Mode) (h : Γ.use i ρ) :
    (G.locked ρ).entry i (use_locked h) = G.lookup i ρ h := by
  change (G.lookup i (ρ ⋆ .plain) _).pull ((compLock ρ .plain).hom.app X) = _
  have e := lock_plain_right.{u} ρ
  cases ρ <;>
    (simp only [eqToHom_refl,Category.comp_id] at e
     rw [e]
     exact Element.pull_id _)

theorem Elab.lookup (G : Scope Γ X) (i : Fin n) (ρ : Mode) (h : Γ.use i ρ) :
    Reads (G.locked ρ) (.var i) (Γ.type i) (G.lookup i ρ h) := by
  rw [← entry_locked]
  exact Elab.var i _

theorem Elab.action (d : Elab (.sub G D s f)) (i : Fin m) (ρ : Mode) (h : Δ.use i ρ) :
    Reads (G.locked ρ) (s i) ((Δ.type i).sub s)
      ((D.lookup i ρ h).pull ((lock ρ).map f)) := by
  let t := D.lookup i ρ h
  let v : t.type.Value := ⟨t.point,rfl⟩
  exact (reads_iff (substitute v ((lock ρ).map f))).mpr (Elab.subTm (d.under ρ) (Elab.lookup D i ρ h))

variable {a : Expr m} {A : Family ((lock μ).obj Y)} {x : Expr n}
    {t : (Locked.subst μ A f).Value}

theorem Elab.pair_zero (d : Elab (.sub G D s f))
    (r : Elab (.tm (G.locked μ) x (a.sub s) (Locked.subst μ A f) t))
    (k : Cell μ ν) :
    Reads (G.locked ν) x (a.sub s) ⟨A.d,(key k).app X ≫ t.val⟩ := by
  have e := (Elab.pair d r).action 0 ν k
  have h : ((D.snoc μ a A).lookup 0 ν k).pull ((lock ν).map (Locked.pair μ A f t)) =
      ⟨A.d,(key k).app X ≫ t.val⟩ :=
    congrArg (Element.mk A.d) (Locked.access_pair μ A k f t)
  rw [h] at e
  change Reads _ x ((a.ren Fin.succ).sub (Fin.cases x s)) _ at e
  rw [Expr.ren_sub] at e
  exact e

theorem pair_succ (D : Scope Δ Y) (μ : Mode) (a : Expr m)
    (A : Family ((lock μ).obj Y)) (f : X ⟶ Y) (t : (Locked.subst μ A f).Value)
    (i : Fin m) (ρ : Mode) (h : Δ.use i ρ) :
    ((D.snoc μ a A).lookup i.succ ρ h).pull ((lock ρ).map (Locked.pair μ A f t)) =
      (D.lookup i ρ h).pull ((lock ρ).map f) := by
  rw [snoc_succ,Element.pull_comp,← CategoryTheory.Functor.map_comp,Locked.pair_projection]

theorem Elab.last (D : Scope Δ Y) (μ : Mode) (a : Expr m)
    (A : Family ((lock μ).obj Y)) :
    Elab (.tm ((D.snoc μ a A).locked μ) (.var 0) (a.ren Fin.succ)
      (Locked.subst μ A (Locked.projection μ A)) (Locked.newest μ A)) := by
  apply (reads_iff (Locked.newest μ A)).mp
  have e := Elab.lookup (D.snoc μ a A) 0 μ (Mode.refl μ)
  have h : (D.snoc μ a A).lookup 0 μ (Mode.refl μ) = ⟨A.d,(Locked.newest μ A).val⟩ := by
    apply congrArg (Element.mk A.d)
    change (key (Mode.refl μ)).app _ ≫ (Locked.newest μ A).val = _
    rw [key_id,NatTrans.id_app,Category.id_comp]
  rw [h] at e
  exact e

end Scope
end RSTT.Triangulated.Context
