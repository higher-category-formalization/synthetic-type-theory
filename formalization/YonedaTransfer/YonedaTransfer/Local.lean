import CovariantTransfer
import Foundation.RSTT.Yoneda

/-! Local validity and the discharge of two ordinary hypotheses. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H K : Ty sig n m} {P : Ty sig n (m+1)} {f g x y : Tm sig n m}

def Real (M : Open.Model.{u} L) (B : Base (language L) n) (Γ : Ctx sig n m)
    (A : Ty sig n m) : Prop :=
  ∀ ⦃W : Double.{u}⦄ ⦃e : Open.Env (stage B) m W⦄, Legal (@M.table) Γ e →
    ∃ T : FamilyAt W, Named (@M.table) e A T ∧ Nonempty T.Value

namespace Real

theorem ofTerm (s : HasType B Γ f A) : Real M B Γ A := by
  intro W e l
  obtain ⟨T,d,v,_⟩ := (M.result s).2 l
  exact ⟨T,d,⟨v⟩⟩

theorem atName (r : Real M B Γ A) (d : IsType B Γ A) {W : Double.{u}}
    {e : Open.Env (stage B) m W} (l : Legal (@M.table) Γ e) {T : FamilyAt W}
    (x : Named (@M.table) e A T) : Nonempty T.Value := by
  obtain ⟨_,a,h⟩ := r l
  cases a.agree x d.regular.ctx.wf d
  exact h

theorem abstractPi (a : IsType B Γ A) (r : Real M B (Γ.snoc A) P) : Real M B Γ (.pi A P) := by
  intro W e l
  obtain ⟨T,d⟩ := (M.result a).2 l
  obtain ⟨Z,b,v⟩ := r (l.snoc a.regular.ctx.wf d)
  exact ⟨_,.pi d b,(Telescope.forallAt T.forget Z.forget).mpr v⟩

theorem weak (p : IsType B (Γ.snoc A) P) : Real M B Γ (A.weakFunext P) := by
  intro W e l
  have d := p.regular.ctx.openCtx.2
  have h := d.regular.ctx.wf
  obtain ⟨T,a⟩ := (M.result d).2 l
  obtain ⟨Z,b⟩ := (M.result p).2 (l.snoc h a)
  exact ⟨_,Weak.reads h a b,⟨Weak.realize T Z⟩⟩

theorem two (a : IsType B Γ A) (_h : IsType B Γ H) (_k : IsType B Γ K)
    (u : Real M B Γ H) (v : Real M B Γ K)
    (p : Witness B ((Γ.snoc H).snoc (K.sub TSub.shift))
      ((A.sub TSub.shift).sub TSub.shift)) : Real M B Γ A := by
  intro W e l
  have w := a.regular.ctx.wf
  obtain ⟨T,d⟩ := (M.result a).2 l
  obtain ⟨Y,b,⟨s⟩⟩ := u l
  obtain ⟨Z,c,⟨t⟩⟩ := v l
  have l' := extendInput (M := M) w l b s
  have c' := name_pull (M := M) w (c.shift w Y) (graph s)
  have r := extendInput (M := M) w l' c' t
  have j := name_pull (M := M) w (d.shift w Y) (graph s)
  have i := name_pull (M := M) w (j.shift w Z) (graph t)
  exact ⟨_,d,atName (M := M) (ofTerm p.typed) p.typed.regular.out r i⟩

end Real

end
end RSTT.Simplicial.Split.External
