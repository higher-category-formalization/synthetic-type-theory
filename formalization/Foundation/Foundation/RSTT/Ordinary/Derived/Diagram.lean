import Foundation.RSTT.Ordinary.Derived.Extension.Common

/-!
# Diagrams on shapes and internal retracts

A diagram on D with values in A is an extension from the empty shape
with constant family A. The codomain may depend on all ambient variables.
-/

namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J : Cube S} {D : Shape I} {A L R : Ty S n m} {f g : Tm S n m}
  {s t : Point S n}

/-- The section is followed by the retraction. Only this composite is required. -/
structure JudgmentalRetract (B : Base T n) (Γ : Ctx S n m) (L R : Ty S n m)
    (i r : Tm S n m) where
  inclusion : HasType B Γ i (.arrow L R)
  retraction : HasType B Γ r (.arrow R L)
  equation : TmEq B Γ (.compose r i) .identity (.arrow L L)

def JudgmentalRetract.ofBodies {i r : Tm S n (m+1)}
    (u : HasType B (Γ.snoc L) i (R.sub TSub.shift))
    (v : HasType B (Γ.snoc R) r (L.sub TSub.shift))
    (e : TmEq B (Γ.snoc L) (r.sub (TSub.snoc TSub.shift i)) (.var 0) (L.sub TSub.shift)) :
    JudgmentalRetract B Γ L R (.lam i) (.lam r) :=
  ⟨.lam u.regular.ctx.openCtx.2 u, .lam v.regular.ctx.openCtx.2 v,
    JudgmentalIso.composeBodies u v e⟩

/-- The pointwise reflexivity witness used by sHoTT. Apply the
judgmental equation at the fresh variable, then convert one endpoint. -/
def JudgmentalRetract.homotopy (h : JudgmentalRetract B Γ L R f g) :
    HasType B Γ (.lam (.refl (.var 0))) (.pi L
      (.path (L.sub TSub.shift) (.app (g.sub TSub.shift) f.expand) (.var 0))) := by
  let x := h.inclusion.expand
  let w := x.regular.ctx
  have v : HasType B _ (g.sub TSub.shift) ((Ty.arrow R L).sub TSub.shift) :=
    h.retraction.weaken w
  have y := Derivation.app v x
  change HasType B _ _ (((L.sub TSub.shift).sub (TSub.lift TSub.shift)).sub (TSub.one f.expand)) at y
  rw [Ty.sub_comp _ (TSub.lift TSub.shift), TSub.lift_one_arg, Ty.sub_comp, TSub.shift_snoc] at y
  have a : HasType B _ (.var 0) (L.sub TSub.shift) := .var w 0
  let e := y.expandLam.sym.trans (h.equation.expandEq.trans a.expandLam)
  exact .lam w.openCtx.2 (.conv (.introId a)
    (.pathEq (.tyRefl a.regular.out) (.sym e) (.refl a)))

/-- Application congruence for the point argument. The generic section
is typed only under D. The equality is checked in B, including its faces. -/
def Derivation.evalPointEq {φ : Shape I} {F : Ty S (n+1) m} {a : Tm S (n+1) m}
    (u : HasType B Γ f (.ext φ D F a)) (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (D.atPoint s)) (q : Holds B (D.atPoint t)) (e : Holds B (.eq s t)) :
    TmEq B Γ (.eval f s) (.eval f t) (F.ps (.single s)) := by
  have h := Derivation.pointOn hs ht p q e u.openSection
  simp only [Ctx.ps_comp, Tm.openSection, Tm.ps, Tm.ps_comp,
    PSub.weaken_single, Ctx.ps_id, Tm.ps_id] at h
  exact h

def Ty.diagram (D : Shape I) (A : Ty S n m) : Ty S n m :=
  .shapePi D (A.ps .weaken)

theorem Ty.diagram_sub (D : Shape I) (A : Ty S n m) (σ : TSub S n m k) :
    (diagram D A).sub σ = diagram D (A.sub σ) := by
  simp only [diagram, shapePi, sub, Tm.sub, mixed]

namespace Diagram

def form (D : Shape I) (c : IsType B Γ A) : IsType B Γ (.diagram D A) :=
  (emptyData c.regular.ctx (c.rebase (.enter c.regular.ctx.wf D))).form

def enter (u : HasType B Γ f (.diagram D A)) (E : Shape J) :
    HasType (B.over E) (Γ.ps .weaken) (f.ps .weaken) (.diagram D (A.ps .weaken)) := by
  have v := u.rebase (.enter u.regular.ctx.wf E)
  simp only [Judgment.ps, Ty.diagram, Ty.shapePi, Ty.ps, Tm.ps, Ty.ps_comp,
    PSub.weaken_lift] at v ⊢
  exact v

def eval (u : HasType B Γ f (.diagram D A)) (hs : Typed B.cube s I)
    (p : Holds B (D.atPoint s)) : HasType B Γ (.eval f s) A := by
  have a := u.openSection.atMember hs p
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at a
  exact a

def evalEq (u : HasType B Γ f (.diagram D A)) (hs : Typed B.cube s I)
    (ht : Typed B.cube t I) (p : Holds B (D.atPoint s)) (q : Holds B (D.atPoint t))
    (e : Holds B (.eq s t)) : TmEq B Γ (.eval f s) (.eval f t) A := by
  have a := u.evalPointEq hs ht p q e
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at a
  exact a

def openBeta {b : Tm S (n+1) m} (w : WFContext B Γ)
    (u : HasType (B.over D) (Γ.ps .weaken) b (A.ps .weaken)) :
    TmEq (B.over D) (Γ.ps .weaken) (Tm.extLam D b).openSection b (A.ps .weaken) :=
  let h := emptyData w u.regular.out
  h.openIntro u (.abortEq (genericMember w.wf (.empty I) (B := B)) (u.restrict w.wf h.inclusion))

/-- Turn an equation on the generic point into a diagram equation by
judgmental η and congruence of extension abstraction. -/
def eqOfOpen (u : HasType B Γ f (.diagram D A)) (v : HasType B Γ g (.diagram D A))
    (e : TmEq (B.over D) (Γ.ps .weaken) f.openSection g.openSection (A.ps .weaken)) :
    TmEq B Γ f g (.diagram D A) :=
  let h := u.regular.out.openExt
  .trans (.extEta u) (.trans (h.congr e (u.openBoundary h.ctx.wf)) (.sym (.extEta v)))

end Diagram

/-- Premises of Figure 3, retaining the actual face context of agreement. -/
structure Branches (B : Base T n) (Γ : Ctx S n m) (p q : Tope S n)
    (a b : Tm S n m) (A : Ty S n m) where
  cover : Holds B (.disj p q)
  family : IsType B Γ A
  left : HasType (B.add p) Γ a A
  right : HasType (B.add q) Γ b A
  agree : TmEq (B.add (.conj p q)) Γ a b A

namespace Branches

variable {p q : Tope S n} (r : Branches B Γ p q f g A)
include r

def paste : HasType B Γ (.glue p q f g) A :=
  .glue r.cover r.family r.left r.right r.agree

def betaL (h : Holds B p) : TmEq B Γ (.glue p q f g) f A :=
  .betaL h r.cover r.family r.left r.right r.agree

def betaR (h : Holds B q) : TmEq B Γ (.glue p q f g) g A :=
  .betaR h r.cover r.family r.left r.right r.agree

end Branches
end RSTT.Ordinary
