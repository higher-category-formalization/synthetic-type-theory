import OpenReedy.Points

/-!
# The three rules changing an entire ordinary context

Read the premise at its generic environment. For a point comparison both
substitutions have the same geometric action on the base. For (*) the map
is first the section of the last display, then its successive lifts through
the suffix. The resulting common value is stable at every test diagram.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}
  {Γ : Ctx sig n m} {A C : Ty sig n m} {a b : Tm sig n m} {T : FamilyAt X}
  {D : Base (language L) n}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem Result.atGeneric {e : Env (stage D) m X} (w : WFContext D Γ)
    (u : Built (@t) (stage D) Γ e) (v : Agrees (@t) e a b A) :
    Result (@t) D Γ (.eq a b A) := by
  refine ⟨⟨_,_,u⟩,?_⟩
  intro W f h
  obtain ⟨g,r⟩ := u.factor h w.wf w
  obtain ⟨T,d,s,x,y⟩ := v
  have z := d.action r
  have l := x.subst r
  have k := y.subst r
  rw [Ty.ps_id,Ty.sub_id] at z
  rw [Tm.ps_id,Tm.sub_id] at l k
  exact ⟨_,z,s.pull g,l,k⟩

theorem Result.points {E : Base (language L) (n+1)} {s r : Point sig n}
    {Γ : Ctx sig (n+1) m} {a : Tm sig (n+1) m} {A : Ty sig (n+1) m}
    (p : PointComparison D s r E) (d : HasType E Γ a A)
    (u : Result (@t) E Γ (.tm a A)) :
    Result (@t) D (Γ.ps (.single s)) (.eq (a.ps (.single s)) (a.ps (.single r))
      (A.ps (.single s))) := by
  obtain ⟨⟨X,e,l⟩,q⟩ := u
  obtain ⟨T,f,v,x⟩ := q (l.legal d.regular.ctx.wf)
  obtain ⟨W,k,g,h,mv⟩ := l.rebase (forgetBase p.left)
  have mv' : Reindexes (@t) e k (.single r) Tm.var g :=
    ⟨Goes.change (.point p) mv.points,mv.vars⟩
  have j := f.action mv
  have a₁ := x.subst mv
  have a₂ := x.subst mv'
  rw [Ty.sub_id] at j
  rw [Tm.sub_id] at a₁ a₂
  exact Result.atGeneric (d.regular.ctx.rebase p.left) h ⟨_,j,v.pull g,a₁,a₂⟩

theorem Built.suffix {m l : Nat} {Y : Ctx sig n m} {Z : Ctx sig n l} {τ : TSub sig n m l}
    (d : HasType D Γ a A) (u : Result (@t) D Γ (.tm a A))
    (o : Over (Γ.snoc A) Γ (.one a) Y Z τ)
    {e : Env (stage D) m X} (p : Built (@t) (stage D) Y e)
    (w : WFContext D Y) :
    ∃ (W : Double.{u}) (f : Env (stage D) l W) (g : Hom W X),
      Built (@t) (stage D) Z f ∧ Reindexes (@t) e f Point.var τ g := by
  induction o generalizing X with
  | nil =>
    cases p with
    | @snoc _ X _ e _ T v j =>
      obtain ⟨s,r⟩ := Reads.atName (u.2 (v.legal w.wf)) w.wf d.regular.out j
      refine ⟨_,_,graph s,v,⟨.id w.wf,rfl⟩,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact r
      | succ i => exact Eval.var e i
  | snoc _ _ ih =>
    cases p with
    | @snoc _ X _ e _ T v j =>
      obtain ⟨W,f,g,b,r⟩ := ih v w.openCtx.1
      have k := j.action r
      rw [Ty.ps_id] at k
      exact ⟨_,_,_,b.snoc k,r.extend T⟩

theorem Result.star {m l : Nat} {Y : Ctx sig n m} {Z : Ctx sig n l} {τ : TSub sig n m l}
    {x y : Tm sig n m} {C : Ty sig n m}
    (d : HasType D Γ a A) (o : Over (Γ.snoc A) Γ (.one a) Y Z τ)
    (j : TmEq D Y x y C) (u : Result (@t) D Γ (.tm a A))
    (v : Result (@t) D Y (.eq x y C)) :
    Result (@t) D Z (.eq (x.sub τ) (y.sub τ) (C.sub τ)) := by
  obtain ⟨⟨X,e,l⟩,q⟩ := v
  obtain ⟨W,f,g,b,r⟩ := Built.suffix d u o l j.regular.ctx
  obtain ⟨T,t₀,s,h,k⟩ := q (l.legal j.regular.ctx.wf)
  have t₁ := t₀.action r
  have a₁ := h.subst r
  have a₂ := k.subst r
  rw [Ty.ps_id] at t₁
  rw [Tm.ps_id] at a₁ a₂
  exact Result.atGeneric (Derivation.star d o j).regular.ctx b ⟨_,t₁,s.pull g,a₁,a₂⟩

end
end RSTT.Simplicial.Split.Open
