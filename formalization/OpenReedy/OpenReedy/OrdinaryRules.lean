import OpenReedy.PathRules

/-!
# Ordinary products and sums in the rule induction

Under a binder the induction hypothesis is evaluated at the generic
variable. Applications and pairs use the actual graph of the argument.
In the congruence rules one shared argument section determines the same
graph for both terms, so the separate syntactic fiber conversion needs
no further semantic transport.
-/
namespace RSTT.Simplicial.Split.Open.Result
open Ordinary Transfer Transfer.Double Families Geometry
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {L : Profile} {t : Table.{u} L}
  {n m : Nat} {D : Base (language L) n} {Γ : Ctx sig n m}
  {A A' : Ty sig n m} {a b a' b' : Tm sig n m}
  {P Q : Ty sig n (m+1)} {d d' : Tm sig n (m+1)} {f g : Tm sig n m}

section Formation

theorem piF (p : IsType D Γ A) (_ : IsType D (Γ.snoc A) P)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.ty P)) :
    Result (@t) D Γ (.ty (.pi A P)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,i⟩ := u.2 l
  obtain ⟨_,j⟩ := v.2 (l.snoc p.regular.ctx.wf i)
  exact ⟨_,.pi i j⟩

theorem sigmaF (p : IsType D Γ A) (_ : IsType D (Γ.snoc A) P)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.ty P)) :
    Result (@t) D Γ (.ty (.sigma A P)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,i⟩ := u.2 l
  obtain ⟨_,j⟩ := v.2 (l.snoc p.regular.ctx.wf i)
  exact ⟨_,.sigma i j⟩

theorem piEq (p : IsType D Γ A) (_ : TyEq D Γ A A') (_ : TyEq D (Γ.snoc A) P Q)
    (_ : Result (@t) D Γ (.ty A)) (u : Result (@t) D Γ (.te A A'))
    (v : Result (@t) D (Γ.snoc A) (.te P Q)) :
    Result (@t) D Γ (.te (.pi A P) (.pi A' Q)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,i,i'⟩ := u.2 l
  obtain ⟨_,j,j'⟩ := v.2 (l.snoc p.regular.ctx.wf i)
  exact ⟨_,.pi i j,.pi i' j'⟩

theorem sigmaEq (p : IsType D Γ A) (_ : TyEq D Γ A A') (_ : TyEq D (Γ.snoc A) P Q)
    (_ : Result (@t) D Γ (.ty A)) (u : Result (@t) D Γ (.te A A'))
    (v : Result (@t) D (Γ.snoc A) (.te P Q)) :
    Result (@t) D Γ (.te (.sigma A P) (.sigma A' Q)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,i,i'⟩ := u.2 l
  obtain ⟨_,j,j'⟩ := v.2 (l.snoc p.regular.ctx.wf i)
  exact ⟨_,.sigma i j,.sigma i' j'⟩

end Formation

section Products

theorem lam (p : IsType D Γ A) (_ : HasType D (Γ.snoc A) d P)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.tm d P)) :
    Result (@t) D Γ (.tm (.lam d) (.pi A P)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,i⟩ := u.2 l
  obtain ⟨_,j,_,y⟩ := v.2 (l.snoc p.regular.ctx.wf i)
  exact ⟨_,.pi i j,_,.lam y⟩

theorem lamEq (p : IsType D Γ A) (_ : TmEq D (Γ.snoc A) d d' P)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.eq d d' P)) :
    Result (@t) D Γ (.eq (.lam d) (.lam d') (.pi A P)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,i⟩ := u.2 l
  obtain ⟨_,j,_,y,y'⟩ := v.2 (l.snoc p.regular.ctx.wf i)
  exact ⟨_,.pi i j,_,.lam y,.lam y'⟩

theorem app (_ : HasType D Γ f (.pi A P)) (p : HasType D Γ a A)
    (u : Result (@t) D Γ (.tm f (.pi A P))) (v : Result (@t) D Γ (.tm a A)) :
    Result (@t) D Γ (.tm (.app f a) (P.sub (.one a))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  have h := p.regular.ctx.wf
  obtain ⟨_,k,s,r⟩ := u.2 l
  cases k with
  | pi i j =>
    obtain ⟨_,x⟩ := Reads.atName (v.2 l) h p.regular.out i
    exact ⟨_,j.inst h x,_,.app r x⟩

theorem appEq (_ : TmEq D Γ f g (.pi A P)) (p : TmEq D Γ a b A)
    (_ : TyEq D Γ (P.sub (.one a)) (P.sub (.one b)))
    (u : Result (@t) D Γ (.eq f g (.pi A P))) (v : Result (@t) D Γ (.eq a b A))
    (_ : Result (@t) D Γ (.te (P.sub (.one a)) (P.sub (.one b)))) :
    Result (@t) D Γ (.eq (.app f a) (.app g b) (P.sub (.one a))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  have h := p.regular.ctx.wf
  obtain ⟨_,k,s,r,r'⟩ := u.2 l
  cases k with
  | pi i j =>
    obtain ⟨_,x,x'⟩ := Agrees.atName (v.2 l) h p.regular.out.1 i
    exact ⟨_,j.inst h x,_,.app r x,.app r' x'⟩

theorem piBeta (p : IsType D Γ A) (_ : HasType D (Γ.snoc A) d P) (_ : HasType D Γ a A)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.tm d P))
    (y : Result (@t) D Γ (.tm a A)) :
    Result (@t) D Γ (.eq (.app (.lam d) a) (d.sub (.one a)) (P.sub (.one a))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  have h := p.regular.ctx.wf
  obtain ⟨T,i⟩ := u.2 l
  obtain ⟨Z,j,s,z⟩ := v.2 (l.snoc h i)
  obtain ⟨r,x⟩ := Reads.atName (y.2 l) h p i
  have m : Reindexes (@t) (e.extend T) e Point.var (.one a) (graph r) := by
    refine ⟨⟨.id h,rfl⟩,?_⟩
    intro k
    cases k using Fin.cases with
    | zero => exact x
    | succ k => exact Eval.var _ k
  have b := z.subst m
  rw [Tm.ps_id] at b
  have c := Eval.app (Eval.lam (T := T) z) x
  rw [Split.piBeta] at c
  exact ⟨_,j.inst h x,_,c,b⟩

theorem piEta (p : HasType D Γ f (.pi A P)) (u : Result (@t) D Γ (.tm f (.pi A P))) :
    Result (@t) D Γ (.eq f (.lam (.app (f.sub TSub.shift) (.var 0))) (.pi A P)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,k,s,r⟩ := u.2 l
  cases k with
  | pi i j =>
    have y := Eval.lam (r.atVar p.regular.ctx.wf)
    rw [Split.piEta] at y
    exact ⟨_,.pi i j,s,r,y⟩

end Products

section Sums

/-- The same two sections give the pair and both of its computation rules. -/
private theorem evaluatePair (p : IsType D Γ A) (q : HasType D Γ b (P.sub (.one a)))
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.ty P))
    (y : Result (@t) D Γ (.tm a A)) (z : Result (@t) D Γ (.tm b (P.sub (.one a))))
    {X : Double.{u}} {e : Env (stage D) m X} (l : Legal (@t) Γ e) :
    Reads (@t) e (.pair a b) (.sigma A P) ∧ Agrees (@t) e (.fst (.pair a b)) a A ∧
      Agrees (@t) e (.snd (.pair a b)) b (P.sub (.one a)) := by
  have h := p.regular.ctx.wf
  obtain ⟨T,i⟩ := u.2 l
  obtain ⟨Z,j⟩ := v.2 (l.snoc h i)
  obtain ⟨s,x⟩ := Reads.atName (y.2 l) h p i
  have k := j.inst h x
  obtain ⟨r,w⟩ := Reads.atName (z.2 l) h q.regular.out k
  have c := Eval.pair (Z := Z) x w
  exact ⟨⟨_,.sigma i j,_,c⟩,⟨T,i,s,.fst c,x⟩,⟨_,k,r,.snd c,w⟩⟩

theorem pair (p : IsType D Γ A) (_ : IsType D (Γ.snoc A) P)
    (_ : HasType D Γ a A) (q : HasType D Γ b (P.sub (.one a)))
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.ty P))
    (y : Result (@t) D Γ (.tm a A)) (z : Result (@t) D Γ (.tm b (P.sub (.one a)))) :
    Result (@t) D Γ (.tm (.pair a b) (.sigma A P)) :=
  ⟨u.1,fun l => (evaluatePair p q u v y z l).1⟩

theorem fstBeta (p : IsType D Γ A) (_ : IsType D (Γ.snoc A) P)
    (_ : HasType D Γ a A) (q : HasType D Γ b (P.sub (.one a)))
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.ty P))
    (y : Result (@t) D Γ (.tm a A)) (z : Result (@t) D Γ (.tm b (P.sub (.one a)))) :
    Result (@t) D Γ (.eq (.fst (.pair a b)) a A) :=
  ⟨u.1,fun l => (evaluatePair p q u v y z l).2.1⟩

theorem sndBeta (p : IsType D Γ A) (_ : IsType D (Γ.snoc A) P)
    (_ : HasType D Γ a A) (q : HasType D Γ b (P.sub (.one a)))
    (_ : TyEq D Γ (P.sub (.one (.fst (.pair a b)))) (P.sub (.one a)))
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.ty P))
    (y : Result (@t) D Γ (.tm a A)) (z : Result (@t) D Γ (.tm b (P.sub (.one a))))
    (_ : Result (@t) D Γ (.te (P.sub (.one (.fst (.pair a b)))) (P.sub (.one a)))) :
    Result (@t) D Γ (.eq (.snd (.pair a b)) b (P.sub (.one a))) :=
  ⟨u.1,fun l => (evaluatePair p q u v y z l).2.2⟩

theorem pairEq (p : IsType D Γ A) (_ : IsType D (Γ.snoc A) P)
    (_ : TmEq D Γ a a' A) (q : TmEq D Γ b b' (P.sub (.one a)))
    (_ : TyEq D Γ (P.sub (.one a)) (P.sub (.one a')))
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) D (Γ.snoc A) (.ty P))
    (y : Result (@t) D Γ (.eq a a' A)) (z : Result (@t) D Γ (.eq b b' (P.sub (.one a))))
    (_ : Result (@t) D Γ (.te (P.sub (.one a)) (P.sub (.one a')))) :
    Result (@t) D Γ (.eq (.pair a b) (.pair a' b') (.sigma A P)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  have h := p.regular.ctx.wf
  obtain ⟨_,i⟩ := u.2 l
  obtain ⟨_,j⟩ := v.2 (l.snoc h i)
  obtain ⟨_,x,x'⟩ := Agrees.atName (y.2 l) h p i
  obtain ⟨_,w,w'⟩ := Agrees.atName (z.2 l) h q.regular.out.1 (j.inst h x)
  exact ⟨_,.sigma i j,_,.pair x w,.pair x' w'⟩

theorem fst (_ : HasType D Γ a (.sigma A P)) (u : Result (@t) D Γ (.tm a (.sigma A P))) :
    Result (@t) D Γ (.tm (.fst a) A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,k,s,r⟩ := u.2 l
  cases k with
  | sigma i j => exact ⟨_,i,_,.fst r⟩

theorem fstEq (_ : TmEq D Γ a b (.sigma A P)) (u : Result (@t) D Γ (.eq a b (.sigma A P))) :
    Result (@t) D Γ (.eq (.fst a) (.fst b) A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,k,s,r,r'⟩ := u.2 l
  cases k with
  | sigma i j => exact ⟨_,i,_,.fst r,.fst r'⟩

theorem snd (p : HasType D Γ a (.sigma A P)) (u : Result (@t) D Γ (.tm a (.sigma A P))) :
    Result (@t) D Γ (.tm (.snd a) (P.sub (.one (.fst a)))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,k,s,r⟩ := u.2 l
  cases k with
  | sigma i j => exact ⟨_,j.inst p.regular.ctx.wf (.fst r),_,.snd r⟩

theorem sndEq (p : TmEq D Γ a b (.sigma A P))
    (_ : TyEq D Γ (P.sub (.one (.fst a))) (P.sub (.one (.fst b))))
    (u : Result (@t) D Γ (.eq a b (.sigma A P)))
    (_ : Result (@t) D Γ (.te (P.sub (.one (.fst a))) (P.sub (.one (.fst b))))) :
    Result (@t) D Γ (.eq (.snd a) (.snd b) (P.sub (.one (.fst a)))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,k,s,r,r'⟩ := u.2 l
  cases k with
  | sigma i j => exact ⟨_,j.inst p.regular.ctx.wf (.fst r),_,.snd r,.snd r'⟩

theorem sigmaEta (_ : HasType D Γ a (.sigma A P)) (u : Result (@t) D Γ (.tm a (.sigma A P))) :
    Result (@t) D Γ (.eq a (.pair (.fst a) (.snd a)) (.sigma A P)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨_,k,s,r⟩ := u.2 l
  cases k with
  | @sigma _ _ _ _ _ _ _ T Z i j =>
    have y := Eval.pair (Z := Z) (.fst r) (.snd r)
    rw [Split.sumEta] at y
    exact ⟨_,.sigma i j,s,r,y⟩

end Sums

end
end RSTT.Simplicial.Split.Open.Result
