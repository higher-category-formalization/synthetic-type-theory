import OpenReedy.Result
import OpenReedy.Identity

/-!
# Rules for ordinary identity types

These are the identity cases of soundness over a legal environment.
For J the annotation fixes the motive via the tagged product inversion
in `Eval.jCongr`. The base and the base case are compared in the fibers
specified by the source equality judgments.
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
  {C C' : Ty sig n (m+2)} {d d' : Tm sig n m}

theorem pathF (p : IsType D Γ A) (_ : HasType D Γ a A) (_ : HasType D Γ b A)
    (P : Result (@t) D Γ (.ty A)) (x : Result (@t) D Γ (.tm a A))
    (y : Result (@t) D Γ (.tm b A)) :
    Result (@t) D Γ (.ty (.path A a b)) := by
  refine ⟨P.1,?_⟩
  intro X e l
  obtain ⟨T,f⟩ := P.2 l
  obtain ⟨s,r⟩ := Reads.atName (x.2 l) p.regular.ctx.wf p f
  obtain ⟨u,z⟩ := Reads.atName (y.2 l) p.regular.ctx.wf p f
  exact ⟨_,.path f r z⟩

theorem pathEq (p : TyEq D Γ A A') (_ : TmEq D Γ a a' A) (_ : TmEq D Γ b b' A)
    (P : Result (@t) D Γ (.te A A')) (x : Result (@t) D Γ (.eq a a' A))
    (y : Result (@t) D Γ (.eq b b' A)) :
    Result (@t) D Γ (.te (.path A a b) (.path A' a' b')) := by
  refine ⟨P.1,?_⟩
  intro X e l
  obtain ⟨T,f,g⟩ := P.2 l
  obtain ⟨s,r,r'⟩ := Agrees.atName (x.2 l) p.regular.ctx.wf p.regular.out.1 f
  obtain ⟨u,z,z'⟩ := Agrees.atName (y.2 l) p.regular.ctx.wf p.regular.out.1 f
  exact ⟨_,.path f r z,.path g r' z'⟩

theorem introId (_ : HasType D Γ a A) (x : Result (@t) D Γ (.tm a A)) :
    Result (@t) D Γ (.tm (.refl a) (.path A a a)) := by
  refine ⟨x.1,?_⟩
  intro X e l
  obtain ⟨T,f,s,r⟩ := x.2 l
  exact Reads.ofEval (Identity.reflName (f.atElem s) r) (.refl r)

theorem reflEq (_ : TmEq D Γ a b A) (x : Result (@t) D Γ (.eq a b A)) :
    Result (@t) D Γ (.eq (.refl a) (.refl b) (.path A a a)) := by
  refine ⟨x.1,?_⟩
  intro X e l
  obtain ⟨T,f,s,r,y⟩ := x.2 l
  exact Agrees.ofEval (Identity.reflName (f.atElem s) r) (.refl r) (.refl y)

theorem idElim (j : IsType D Γ (A.jType a C)) (_ : HasType D Γ a A)
    (p : HasType D Γ d (C.atPath a (.refl a)))
    (J : Result (@t) D Γ (.ty (A.jType a C))) (x : Result (@t) D Γ (.tm a A))
    (y : Result (@t) D Γ (.tm d (C.atPath a (.refl a)))) :
    Result (@t) D Γ (.tm (.j (A.jType a C) d) (A.jType a C)) := by
  refine ⟨J.1,?_⟩
  intro X e l
  obtain ⟨T,u⟩ := J.2 l
  obtain ⟨_,f,s,r⟩ := x.2 l
  obtain ⟨_,g,z,b⟩ := y.2 l
  obtain ⟨q,v,_⟩ := Eval.jBeta j.regular.ctx.wf j p.regular.out u r (f.atElem s) b (g.atElem z)
  exact ⟨T,u,q,v⟩

theorem jBeta (j : IsType D Γ (A.jType a C)) (_ : HasType D Γ a A)
    (p : HasType D Γ d (C.atPath a (.refl a)))
    (J : Result (@t) D Γ (.ty (A.jType a C))) (x : Result (@t) D Γ (.tm a A))
    (y : Result (@t) D Γ (.tm d (C.atPath a (.refl a)))) :
    Result (@t) D Γ (.eq (.app (.app (.j (A.jType a C) d) a) (.refl a)) d
      (C.atPath a (.refl a))) := by
  refine ⟨J.1,?_⟩
  intro X e l
  obtain ⟨T,u⟩ := J.2 l
  obtain ⟨_,f,s,r⟩ := x.2 l
  obtain ⟨_,g,z,b⟩ := y.2 l
  obtain ⟨_,_,v⟩ := Eval.jBeta j.regular.ctx.wf j p.regular.out u r (f.atElem s) b (g.atElem z)
  exact ⟨_,g,z,v,b⟩

theorem jEq (j : TyEq D Γ (A.jType a C) (A'.jType a' C')) (p : TyEq D Γ A A')
    (_ : TmEq D Γ a a' A)
    (k : TyEq D Γ (C.atPath a (.refl a)) (C'.atPath a' (.refl a')))
    (_ : TmEq D Γ d d' (C.atPath a (.refl a)))
    (J : Result (@t) D Γ (.te (A.jType a C) (A'.jType a' C')))
    (P : Result (@t) D Γ (.te A A')) (x : Result (@t) D Γ (.eq a a' A))
    (K : Result (@t) D Γ (.te (C.atPath a (.refl a)) (C'.atPath a' (.refl a'))))
    (y : Result (@t) D Γ (.eq d d' (C.atPath a (.refl a)))) :
    Result (@t) D Γ (.eq (.j (A.jType a C) d) (.j (A'.jType a' C') d') (A.jType a C)) := by
  refine ⟨J.1,?_⟩
  intro X e l
  have h := j.regular.ctx.wf
  obtain ⟨T,u,u'⟩ := J.2 l
  obtain ⟨_,f,f'⟩ := P.2 l
  obtain ⟨_,g,g'⟩ := K.2 l
  obtain ⟨s,r,r'⟩ := Agrees.atName (x.2 l) h p.regular.out.1 f
  obtain ⟨z,b,b'⟩ := Agrees.atName (y.2 l) h k.regular.out.1 g
  exact ⟨T,u,Eval.jCongr h j.regular.out.1 k.regular.out.1 j.regular.out.2 k.regular.out.2
    u r (f.atElem s) b (g.atElem z) u' r' (f'.atElem s) b' (g'.atElem z)⟩

end
end RSTT.Simplicial.Split.Open.Result
