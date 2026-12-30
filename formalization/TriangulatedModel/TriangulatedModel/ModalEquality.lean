import TriangulatedModel.ModalSubstitution

/-!
# Modal computations in raw syntax and in diagrams

A checked equation supplies the typed raw equality and elaborates
both endpoints to a common element. In particular the explicit
weakening and application in function eta are interpreted.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] kanQuillenModelCategory

open ModeAction
namespace Scope
variable {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
    {ν μ : Mode} {a x : Expr n} {c y : Expr (n+1)}

structure Computes (G : Scope Γ X) (x y a : Expr n) (v : Element X) : Prop where
  eq : Derives Γ (.eq x y a)
  left : Reads G x a v
  right : Reads G y a v

section
variable {A : Family ((lock μ).obj X)} {C : Family (Locked.total μ A)}
    {t : A.Value} {b : C.Value} {f : (Locked.pi μ A C).Value}

theorem Elab.beta (u : Elab (.ty (G.locked μ) a A))
    (m : Elab (.ty (G.snoc μ a A) c C)) (d : Elab (.tm (G.snoc μ a A) y c C b))
    (e : Elab (.tm (G.locked μ) x a A t)) :
    Computes G (.ap μ (.lam μ a y) x) (y.sub (LICS.single x)) (c.sub (LICS.single x))
      ⟨C.d,(Locked.app μ A C (Locked.lam μ A C b) t).val⟩ := by
  refine ⟨.beta u.forget m.forget d.forget e.forget,
    (reads_iff _).mpr (Elab.ap (u.lam m d) e),?_⟩
  rw [Locked.app_beta]
  exact (reads_iff _).mpr (Elab.subTm e.single d)

theorem var_graph (μ : Mode) (A : Family ((lock μ).obj X)) :
    Locked.graph μ (Locked.subst μ A (Locked.projection μ A)) (Locked.newest μ A) ≫
      Locked.lift μ A (Locked.projection μ A) = 𝟙 _ := by
  apply Locked.ext
  · rw [Category.assoc,Locked.lift_projection,Locked.graph_projection_assoc,Category.id_comp]
  · rw [CategoryTheory.Functor.map_comp,Category.assoc,Locked.lift_newest,
      Locked.graph_newest,CategoryTheory.Functor.map_id,Category.id_comp]

theorem Elab.openPi (d : Elab (.tm G x (.pi μ a c) (Locked.pi μ A C) f)) :
    Elab (.tm (G.snoc μ a A) (.ap μ (x.ren Fin.succ) (.var 0)) c C
      (Locked.body μ A C f)) := by
  let p := Locked.projection μ A
  let B := Locked.subst μ A p
  let H := C.pull (Locked.lift μ A p)
  have e : Elab (.tm (G.snoc μ a A) (x.ren Fin.succ)
      (.pi μ (a.ren Fin.succ) (c.ren (LICS.up Fin.succ))) (Locked.pi μ B H)
      (Locked.rebase μ A C f p)) := by
    apply (reads_iff _).mp
    have w := Elab.subTm (Elab.proj G μ a A) d
    rw [wk,Expr.var_ren,Expr.var_ren,Expr.ren] at w
    exact (reads_iff (substitute f p)).mpr w
  have t := (reads_iff (Locked.app μ B H _ (Locked.newest μ A))).mpr
    (Elab.ap e (Elab.last G μ a A))
  rw [Expr.eta_domain] at t
  apply (reads_iff _).mp
  have h : (Locked.app μ B H (Locked.rebase μ A C f p) (Locked.newest μ A)).val =
      (Locked.body μ A C f).val := by
    unfold H B
    rw [Locked.app,Locked.body_subst]
    change Locked.graph μ B (Locked.newest μ A) ≫ Locked.lift μ A p ≫ _ = _
    rw [← Category.assoc,var_graph,Category.id_comp]
  rw [h] at t
  exact t

theorem Elab.eta (u : Elab (.ty (G.locked μ) a A)) (m : Elab (.ty (G.snoc μ a A) c C))
    (d : Elab (.tm G x (.pi μ a c) (Locked.pi μ A C) f)) :
    Computes G (.lam μ a (.ap μ (x.ren Fin.succ) (.var 0))) x (.pi μ a c)
      ⟨(Locked.pi μ A C).d,f.val⟩ := by
  refine ⟨.eta u.forget m.forget d.forget,?_,(reads_iff _).mpr d⟩
  have e := u.lam m d.openPi
  rw [Locked.pi_eta] at e
  exact (reads_iff _).mpr e
end

section
variable {A : Family ((lock μ).obj ((lock ν).obj X))} {R : Locked.Factor μ A}
    {M : Family (Locked.target ν μ A R)} {t : A.Value}
    {b : (M.pull (Locked.branch ν μ A R)).Value}

theorem Elab.joint (e : Elab (.tm ((G.locked ν).locked μ) x a A t)) :
    Elab (.tm (G.locked (ν ⋆ μ)) x a (Locked.combined ν μ A) (Locked.joint ν μ A t)) := by
  have w := Elab.subTm (Elab.combine G ν μ) e
  rw [Expr.sub_id,Expr.sub_id] at w
  exact w

theorem Elab.letBeta (u : Elab (.ty ((G.locked ν).locked μ) a A))
    (m : Elab (.ty (G.snoc ν (.box μ a) (Locked.boxAt μ A R)) c M))
    (d : Elab (.tm (G.bindContext ν μ a A) y (c.sub (LICS.branch μ))
      (M.pull (Locked.branch ν μ A R)) b))
    (e : Elab (.tm ((G.locked ν).locked μ) x a A t)) :
    Computes G (.letMod ν μ c (.intro μ x) y) (y.sub (LICS.single x))
      (c.sub (LICS.single (.intro μ x)))
      ⟨M.d,(Locked.letMod ν μ A R M b (Locked.introAt μ A R t)).val⟩ := by
  have a' : Derives (Γ.lock (ν ⋆ μ)) (.ty a) := by
    rw [← Ctx.lock_lock]
    exact u.forget
  refine ⟨.letBeta a' m.forget d.forget e.joint.forget,
    (reads_iff _).mpr (Elab.letMod u m d (Elab.intro R e)),?_⟩
  have w := Elab.subTm e.joint.single d
  rw [motive_beta] at w
  have z := (reads_iff (substitute b (Locked.introGraph ν μ A t))).mpr w
  rw [Locked.letMod_beta]
  exact z
end

end Scope
end RSTT.Triangulated.Context
