import OpenReedy.Result
import OpenReedy.Glue
import OpenReedy.Extension

/-!
# Figures 3 and 4 over test diagrams

The rules here lift the local pasting and extension constructions to
semantic judgments. Each lemma follows the premise order of the
corresponding derivation constructor. Unused premises remain explicit
to allow direct application in the simultaneous induction.
-/
namespace RSTT.Simplicial.Split.Open.Result
open Ordinary Transfer Transfer.Double Families Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {L : Profile} {t : Table.{u} L} {n m : Nat}
  {D : Base (language L) n} {Γ : Ctx sig n m}

section Pasting
variable {p q : Tope sig n} {A : Ty sig n m} {a a' b b' : Tm sig n m}

theorem abort (h : Holds D .bot) (_ : IsType D Γ A)
    (u : Result (@t) D Γ (.ty A)) : Result (@t) D Γ (.tm .abort A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,f⟩ := u.2 l
  exact ⟨T,f,_,.void e h T⟩

theorem abortEq (h : Holds D .bot) (_ : HasType D Γ a A)
    (u : Result (@t) D Γ (.tm a A)) : Result (@t) D Γ (.eq a .abort A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,f,s,x⟩ := u.2 l
  refine ⟨T,f,s,x,?_⟩
  rw [Geometry.empty h e.pts s (Geometry.abort h e.pts T.name)]
  exact .void e h T

private theorem step (h : WF D.cube D.faces) (d : Descent.Step (stage D) a b)
    (u : Result (@t) D Γ (.tm a A)) : Result (@t) D Γ (.eq a b A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,f,s,x⟩ := u.2 l
  exact ⟨T,f,s,x,x.step (substitution (@t)) h d⟩

theorem glue (h : Holds D (.disj p q)) (j : IsType D Γ A)
    (_ : HasType (D.add p) Γ a A) (_ : HasType (D.add q) Γ b A)
    (c : TmEq (D.add (.conj p q)) Γ a b A)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) (D.add p) Γ (.tm a A))
    (w : Result (@t) (D.add q) Γ (.tm b A))
    (z : Result (@t) (D.add (.conj p q)) Γ (.eq a b A)) :
    Result (@t) D Γ (.tm (.glue p q a b) A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,f⟩ := u.2 l
  have hp := leftForm (B := D) h
  have hq := rightForm (B := D) h
  have hr := overlapForm (B := D) h
  obtain ⟨s,x⟩ := Reads.atName (v.2 (l.face h.context hp)) (h.context.cons hp) j (f.face h.context hp)
  obtain ⟨r,y⟩ := Reads.atName (w.2 (l.face h.context hq)) (h.context.cons hq) j (f.face h.context hq)
  obtain ⟨k,x',y'⟩ := Agrees.atName (z.2 (l.face h.context hr)) (h.context.cons hr) j
    (f.face h.context hr)
  exact ⟨T,f,Glue.intro h c.regular.out.2.1 c.regular.out.2.2 x y x' y'⟩

theorem betaL (d : Holds D p) (h : Holds D (.disj p q)) (j : IsType D Γ A)
    (a₀ : HasType (D.add p) Γ a A) (b₀ : HasType (D.add q) Γ b A)
    (c : TmEq (D.add (.conj p q)) Γ a b A)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) (D.add p) Γ (.tm a A))
    (w : Result (@t) (D.add q) Γ (.tm b A))
    (z : Result (@t) (D.add (.conj p q)) Γ (.eq a b A)) :
    Result (@t) D Γ (.eq (.glue p q a b) a A) :=
  step h.context (.left d) (glue h j a₀ b₀ c u v w z)

theorem betaR (d : Holds D q) (h : Holds D (.disj p q)) (j : IsType D Γ A)
    (a₀ : HasType (D.add p) Γ a A) (b₀ : HasType (D.add q) Γ b A)
    (c : TmEq (D.add (.conj p q)) Γ a b A)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) (D.add p) Γ (.tm a A))
    (w : Result (@t) (D.add q) Γ (.tm b A))
    (z : Result (@t) (D.add (.conj p q)) Γ (.eq a b A)) :
    Result (@t) D Γ (.eq (.glue p q a b) b A) :=
  step h.context (.right d) (glue h j a₀ b₀ c u v w z)

theorem eta (h : Holds D (.disj p q)) (_ : HasType D Γ a A)
    (u : Result (@t) D Γ (.tm a A)) : Result (@t) D Γ (.eq a (.glue p q a a) A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,f,s,x⟩ := u.2 l
  exact ⟨T,f,s,x,Glue.eta h x⟩

theorem glueEq (h : Holds D (.disj p q)) (j : IsType D Γ A)
    (_ : TmEq (D.add p) Γ a a' A) (_ : TmEq (D.add q) Γ b b' A)
    (c : TmEq (D.add (.conj p q)) Γ a b A)
    (_ : TmEq (D.add (.conj p q)) Γ a' b' A)
    (u : Result (@t) D Γ (.ty A)) (v : Result (@t) (D.add p) Γ (.eq a a' A))
    (w : Result (@t) (D.add q) Γ (.eq b b' A))
    (z : Result (@t) (D.add (.conj p q)) Γ (.eq a b A))
    (_ : Result (@t) (D.add (.conj p q)) Γ (.eq a' b' A)) :
    Result (@t) D Γ (.eq (.glue p q a b) (.glue p q a' b') A) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,f⟩ := u.2 l
  have hp := leftForm (B := D) h
  have hq := rightForm (B := D) h
  have hr := overlapForm (B := D) h
  obtain ⟨s,x,x'⟩ := Agrees.atName (v.2 (l.face h.context hp)) (h.context.cons hp) j
    (f.face h.context hp)
  obtain ⟨r,y,y'⟩ := Agrees.atName (w.2 (l.face h.context hq)) (h.context.cons hq) j
    (f.face h.context hq)
  obtain ⟨k,x₀,y₀⟩ := Agrees.atName (z.2 (l.face h.context hr)) (h.context.cons hr) j
    (f.face h.context hr)
  exact ⟨T,f,Glue.glueEq h c.regular.out.2.1 c.regular.out.2.2 x y x₀ y₀ x' y'⟩

end Pasting

section Extensions
variable {I : Cube sig} {φ ψ : Shape I} {A C : Ty sig (n+1) m}
  {a a' b c : Tm sig (n+1) m} {f g : Tm sig n m} {s : Point sig n}

private theorem atPoint {X : Double.{u}} {e : Env (stage D) m X} {Z : FamilyAt (prod X (geo ψ))}
    (hs : Typed D.cube s I) (h : Holds D (ψ.atPoint s)) (w : Named (@t) (e.over ψ) A Z) :
    Named (@t) e (A.ps (.single s)) (Z.pull (Families.pair (.id _) (point e.pts hs h))) := by
  have r : Reindexes (@t) (e.over ψ) e (.single s) Tm.var (Families.pair (.id _) (point e.pts hs h)) := by
    refine ⟨⟨.member hs h,?_⟩,fun j => Eval.var e j⟩
    apply Hom.ext
    intro i j z
    apply Subtype.ext
    funext k
    cases k using Fin.cases <;> rfl
  have v := w.action r
  rw [Ty.sub_id] at v
  exact v

theorem extF (i : Shape.Inclusion theory φ ψ) (d : WFContext D Γ)
    (j : IsType (D.over ψ) (Γ.ps .weaken) A) (_ : HasType (D.over φ) (Γ.ps .weaken) a A)
    (u : Result (@t) D Γ .ctx)
    (v : Result (@t) (D.over ψ) (Γ.ps .weaken) (.ty A))
    (w : Result (@t) (D.over φ) (Γ.ps .weaken) (.tm a A)) :
    Result (@t) D Γ (.ty (.ext φ ψ A a)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z⟩ := v.2 (l.over d.wf ψ)
  obtain ⟨k,x⟩ := Reads.atName (w.2 (l.over d.wf φ))
    (BaseMap.enter (B := D) d.wf φ).wf j (Named.boundary d.wf i z)
  exact ⟨_,.ext i z x⟩

theorem extIntro (i : Shape.Inclusion theory φ ψ) (d : WFContext D Γ)
    (j : IsType (D.over ψ) (Γ.ps .weaken) A) (_ : HasType (D.over φ) (Γ.ps .weaken) a A)
    (_ : HasType (D.over ψ) (Γ.ps .weaken) b A) (r : TmEq (D.over φ) (Γ.ps .weaken) b a A)
    (u : Result (@t) D Γ .ctx)
    (v : Result (@t) (D.over ψ) (Γ.ps .weaken) (.ty A))
    (_ : Result (@t) (D.over φ) (Γ.ps .weaken) (.tm a A))
    (w : Result (@t) (D.over ψ) (Γ.ps .weaken) (.tm b A))
    (y : Result (@t) (D.over φ) (Γ.ps .weaken) (.eq b a A)) :
    Result (@t) D Γ (.tm (.extLam ψ b) (.ext φ ψ A a)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z⟩ := v.2 (l.over d.wf ψ)
  obtain ⟨k,x⟩ := Reads.atName (w.2 (l.over d.wf ψ)) (BaseMap.enter (B := D) d.wf ψ).wf j z
  obtain ⟨r₀,y₀,y₁⟩ := Agrees.atName (y.2 (l.over d.wf φ))
    (BaseMap.enter (B := D) d.wf φ).wf j (Named.boundary d.wf i z)
  exact ⟨_,.ext i z y₁,_,Ext.extIntro d.wf i T r₀ r.regular.out.2.1 x y₀⟩

private theorem evaluate (hs : Typed D.cube s I) (h : Holds D (ψ.atPoint s))
    (u : Result (@t) D Γ (.tm f (.ext φ ψ A a))) :
    Result (@t) D Γ (.tm (.eval f s) (A.ps (.single s))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z,k,x⟩ := u.2 l
  cases z with
  | ext i y _ => exact ⟨_,atPoint hs h y,_,.eval i hs h x⟩

theorem evalAt (_ : HasType D Γ f (.ext φ ψ A a)) (hs : Typed D.cube s I)
    (h : Holds D (ψ.atPoint s)) (_ : IsType D Γ (A.ps (.single s)))
    (u : Result (@t) D Γ (.tm f (.ext φ ψ A a)))
    (_ : Result (@t) D Γ (.ty (A.ps (.single s)))) :
    Result (@t) D Γ (.tm (.eval f s) (A.ps (.single s))) :=
  evaluate hs h u

theorem boundary (_ : HasType D Γ f (.ext φ ψ A a)) (hs : Typed D.cube s I)
    (h : Holds D (φ.atPoint s)) (u : Result (@t) D Γ (.tm f (.ext φ ψ A a))) :
    Result (@t) D Γ (.eq (.eval f s) (a.ps (.single s)) (A.ps (.single s))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z,k,x⟩ := u.2 l
  cases z with
  | @ext _ _ _ _ _ _ _ _ _ _ Z i r y a₀ =>
    exact ⟨_,atPoint hs h (Named.boundary h.context i y),
      r.pull (Families.pair (.id _) (point e.pts hs h)),Ext.boundary i Z r hs h x,
      a₀.atMember (substitution (@t)) hs h⟩

theorem extBeta (i : Shape.Inclusion theory φ ψ) (d : WFContext D Γ)
    (j : IsType (D.over ψ) (Γ.ps .weaken) A) (j₀ : HasType (D.over φ) (Γ.ps .weaken) a A)
    (j₁ : HasType (D.over ψ) (Γ.ps .weaken) b A) (r : TmEq (D.over φ) (Γ.ps .weaken) b a A)
    (hs : Typed D.cube s I) (h : Holds D (ψ.atPoint s))
    (u : Result (@t) D Γ .ctx)
    (v : Result (@t) (D.over ψ) (Γ.ps .weaken) (.ty A))
    (v₀ : Result (@t) (D.over φ) (Γ.ps .weaken) (.tm a A))
    (w : Result (@t) (D.over ψ) (Γ.ps .weaken) (.tm b A))
    (y : Result (@t) (D.over φ) (Γ.ps .weaken) (.eq b a A)) :
    Result (@t) D Γ (.eq (.eval (.extLam ψ b) s) (b.ps (.single s)) (A.ps (.single s))) :=
  step d.wf .ext (evaluate hs h (extIntro i d j j₀ j₁ r u v v₀ w y))

theorem extEta (j : HasType D Γ f (.ext φ ψ A a))
    (u : Result (@t) D Γ (.tm f (.ext φ ψ A a))) :
    Result (@t) D Γ (.eq f (.extLam ψ f.openSection) (.ext φ ψ A a)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z,k,x⟩ := u.2 l
  cases z with
  | @ext _ _ _ _ _ _ _ _ _ _ Z i r y a₀ =>
    exact ⟨_,.ext i y a₀,k,x,Ext.extEta j.regular.ctx.wf i Z r x⟩

theorem extEq (i : Shape.Inclusion theory φ ψ) (d : WFContext D Γ)
    (j : TyEq (D.over ψ) (Γ.ps .weaken) A C)
    (_ : TmEq (D.over φ) (Γ.ps .weaken) a a' A)
    (u : Result (@t) D Γ .ctx)
    (v : Result (@t) (D.over ψ) (Γ.ps .weaken) (.te A C))
    (w : Result (@t) (D.over φ) (Γ.ps .weaken) (.eq a a' A)) :
    Result (@t) D Γ (.te (.ext φ ψ A a) (.ext φ ψ C a')) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z,z'⟩ := v.2 (l.over d.wf ψ)
  obtain ⟨k,x,x'⟩ := Agrees.atName (w.2 (l.over d.wf φ))
    (BaseMap.enter (B := D) d.wf φ).wf j.regular.out.1 (Named.boundary d.wf i z)
  exact ⟨_,.ext i z x,.ext i z' x'⟩

theorem extLamEq (i : Shape.Inclusion theory φ ψ) (d : WFContext D Γ)
    (j : IsType (D.over ψ) (Γ.ps .weaken) A) (_ : HasType (D.over φ) (Γ.ps .weaken) a A)
    (_ : TmEq (D.over ψ) (Γ.ps .weaken) b c A) (r : TmEq (D.over φ) (Γ.ps .weaken) b a A)
    (u : Result (@t) D Γ .ctx)
    (v : Result (@t) (D.over ψ) (Γ.ps .weaken) (.ty A))
    (_ : Result (@t) (D.over φ) (Γ.ps .weaken) (.tm a A))
    (w : Result (@t) (D.over ψ) (Γ.ps .weaken) (.eq b c A))
    (y : Result (@t) (D.over φ) (Γ.ps .weaken) (.eq b a A)) :
    Result (@t) D Γ (.eq (.extLam ψ b) (.extLam ψ c) (.ext φ ψ A a)) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z⟩ := v.2 (l.over d.wf ψ)
  obtain ⟨k,x,x'⟩ := Agrees.atName (w.2 (l.over d.wf ψ)) (BaseMap.enter (B := D) d.wf ψ).wf j z
  obtain ⟨r₀,y₀,y₁⟩ := Agrees.atName (y.2 (l.over d.wf φ))
    (BaseMap.enter (B := D) d.wf φ).wf j (Named.boundary d.wf i z)
  exact ⟨_,.ext i z y₁,Ext.extLamEq d.wf i T r₀ r.regular.out.2.1 x y₀ x'⟩

theorem evalEq (_ : TmEq D Γ f g (.ext φ ψ A a)) (hs : Typed D.cube s I)
    (h : Holds D (ψ.atPoint s)) (u : Result (@t) D Γ (.eq f g (.ext φ ψ A a))) :
    Result (@t) D Γ (.eq (.eval f s) (.eval g s) (A.ps (.single s))) := by
  refine ⟨u.1,?_⟩
  intro X e l
  obtain ⟨T,z,k,x,x'⟩ := u.2 l
  cases z with
  | ext i y _ => exact ⟨_,atPoint hs h y,_,.eval i hs h x,.eval i hs h x'⟩

end Extensions

end
end RSTT.Simplicial.Split.Open.Result
