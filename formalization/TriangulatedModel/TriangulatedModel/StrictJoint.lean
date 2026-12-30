import TriangulatedModel.StrictOut
import TriangulatedModel.Russell

/-!
# Joint evaluation at an open flat parameter

The two languages share the underlying cubical family. The
type in the adjoint context is obtained by comparing the
strictly locked world with that context.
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
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

namespace Bridge
variable (G : World.{u+1}) (A : Fam G.lock) (h : A.d.Bounded)


variable {g : FlatParameters.Env} {H : Scope.Frame g G.obj}
    {a t : TT.Expr} {x : (argument G A h).Value}
    {γ α : ModalSTT.Raw} {ρ : Nat → Value.{u+1}}

theorem joint (hx : Russell.Elab (.tm H t (.one .flat a) (argument G A h) x))
    (hg : eval ρ γ = .c G) (ha : eval ρ α = .t G.lock A) :
    Russell.Elab (.tm H (.one .out t) a (output G A) (Locked.out (G.opened A) h x)) ∧
    WeakEquivalence (bridge G A h) ∧
    ∃ (s : (G.motive A).Value) (v : (output G A).Value),
      eval ρ (γ.extract α) = .m (G.extend (target G A)) (G.motive A) s ∧
      v.val = (argument G A h).graph x ≫ bridge G A h ≫ s.val ∧
      Nonempty ((output G A).identity (Locked.out (G.opened A) h x) v).Value :=
  ⟨.out hx,weak G A h,G.counit A,readAt G A h x,eval_extract _ _ hg ha,
    readAt_eq G A h x,⟨termPath G A h x⟩⟩

theorem live_open {X : Cubes.{u+1}} (B : Family ((ModeAction.lock .flat).obj X)) :
    (live X).opened B = B := pull_id B

section
variable {X : Cubes.{u+1}} {K : Scope.Frame g X}
    (B : Family ((ModeAction.lock .flat).obj X)) (b : B.d.Bounded)
    {z : (Locked.smallBox .flat B b).Value}
    (hz : Russell.Elab (.tm K t (.one .flat a) (Locked.smallBox .flat B b) z))

include hz in
private theorem via_lock (C : Fam (live X).lock) (e : B = (live X).opened C)
    (hg : eval ρ γ = .c (live X)) (ha : eval ρ α = .t (live X).lock C) :
    ∃ (i : (Locked.smallBox .flat B b).total ⟶ (target (live X) C).total)
      (s : ((live X).motive C).Value) (v : (Locked.unlocked B).Value),
      WeakEquivalence i ∧
      eval ρ (γ.extract α) = .m ((live X).extend (target (live X) C)) _ s ∧
      HEq v.val ((Locked.smallBox .flat B b).graph z ≫ i ≫ s.val) ∧
      Nonempty ((Locked.unlocked B).identity (Locked.out B b z) v).Value := by
  subst B
  obtain ⟨_,w,s,v,ev,k,p⟩ := joint (live X) C b hz hg ha
  exact ⟨bridge (live X) C b,s,v,w,ev,heq_of_eq k,p⟩

include hz in
theorem live_joint (hg : eval ρ γ = .c (live X)) (ha : eval ρ α = .t (live X).lock B) :
    Russell.Elab (.tm K (.one .out t) a (Locked.unlocked B) (Locked.out B b z)) ∧
    ∃ (i : (Locked.smallBox .flat B b).total ⟶ (target (live X) B).total)
      (s : ((live X).motive B).Value) (v : (Locked.unlocked B).Value),
      WeakEquivalence i ∧
      eval ρ (γ.extract α) = .m ((live X).extend (target (live X) B)) _ s ∧
      v.val = (Locked.smallBox .flat B b).graph z ≫ i ≫ s.val ∧
      Nonempty ((Locked.unlocked B).identity (Locked.out B b z) v).Value := by
  obtain ⟨i,s,v,w,ev,k,p⟩ := via_lock B b hz B (live_open B).symm hg ha
  exact ⟨.out hz,i,s,v,w,ev,eq_of_heq k,p⟩

end

end Bridge

end World
end StrictFlat
end Context
end RSTT.Triangulated
