import Foundation.RSTT.Ordinary.Derived.Identity.Internal
import Foundation.RSTT.Simplicial

/-!
# Directed arrows (RS 5.1)

The two endpoints are judgmental boundary conditions. An edge packages
the endpoint typings alongside the section, so callers do not need a
syntactic inversion lemma for a glued term.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

abbrev line := simplex 1
abbrev triangle := simplex 2

def ends (x y : Tm sig n m) (s : Point sig n) : Tm sig n m :=
  .glue (.eq zero s) (.eq s one) x y

def hom (A : Ty sig n m) (x y : Tm sig n m) : Ty sig n m :=
  .ext boundary₁ line (A.ps .weaken) (ends (x.ps .weaken) (y.ps .weaken) (.var 0))

theorem hom_sub (A : Ty sig n m) (x y : Tm sig n m) (σ : TSub sig n m l) :
    (hom A x y).sub σ = hom (A.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [hom, ends, Ty.sub, Tm.sub, Ty.mixed, Tm.mixed]

theorem hom_ps {j : Nat} (A : Ty sig n m) (x y : Tm sig n m) (ρ : PSub sig n j) :
    (hom A x y).ps ρ = hom (A.ps ρ) (x.ps ρ) (y.ps ρ) := by
  simp only [hom, ends, Ty.ps, Tm.ps, Ty.ps_comp, Tm.ps_comp, PSub.weaken_lift]
  rfl

def endpointBranches (u : HasType B Γ x A) (v : HasType B Γ y A)
    (hs : Typed B.cube s interval) (d : Holds B (boundary₁.atPoint s)) :
    Branches B Γ (.eq zero s) (.eq s one) x y A := by
  let w := u.regular.ctx
  let i := Form.eq typedZero hs
  let j := Form.eq hs typedOne
  let h : Holds (B.add (.conj (.eq zero s) (.eq s one))) (.conj (.eq zero s) (.eq s one)) :=
    bySlot (w.wf.cons (.conj i j)) .here
  let bot : Holds (B.add (.conj (.eq zero s) (.eq s one))) .bot :=
    ⟨h.context, distinct (.trans h.proof.left h.proof.right)⟩
  exact ⟨d, u.regular.out, u.addHyp w i, v.addHyp w j,
    .trans (.abortEq bot (u.addHyp w (.conj i j))) (.sym (.abortEq bot (v.addHyp w (.conj i j))))⟩

def homData (u : HasType B Γ x A) (v : HasType B Γ y A) :
    ExtensionData B Γ boundary₁ line (A.ps .weaken) (ends (x.ps .weaken) (y.ps .weaken) (.var 0)) :=
  let w := u.regular.ctx
  let j := BaseMap.enter (B := B) w.wf boundary₁
  ⟨⟨.truth⟩, w, u.regular.out.rebase (.enter w.wf line),
    (endpointBranches (u.rebase j) (v.rebase j) (.var 0) (genericMember w.wf boundary₁)).paste⟩

def homForm (u : HasType B Γ x A) (v : HasType B Γ y A) : IsType B Γ (hom A x y) :=
  (homData u v).form

structure Edge (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (x y f : Tm sig n m) where
  src : HasType B Γ x A
  tgt : HasType B Γ y A
  arrow : HasType B Γ f (hom A x y)

namespace Edge
variable (u : Edge B Γ A x y f)
include u

def sub (r : TypedSubst B Γ Δ σ) : Edge B Δ (A.sub σ) (x.sub σ) (y.sub σ) (f.sub σ) :=
  ⟨u.src.replace r, u.tgt.replace r, by rw [← hom_sub]; exact u.arrow.replace r⟩

def wk (w : IsType B Γ D) : Edge B (Γ.snoc D) (A.sub TSub.shift) (x.sub TSub.shift)
    (y.sub TSub.shift) (f.sub TSub.shift) := u.sub (.shift w.extend)

def enter {I : Cube sig} (K : Shape I) : Edge (B.over K) (Γ.ps .weaken)
    (A.ps .weaken) (x.ps .weaken) (y.ps .weaken) (f.ps .weaken) :=
  let r := BaseMap.enter (B := B) u.src.regular.ctx.wf K
  ⟨u.src.rebase r, u.tgt.rebase r, by rw [← hom_ps]; exact u.arrow.rebase r⟩

def add {p : Tope sig n} (a : Form B.cube p) : Edge (B.add p) Γ A x y f :=
  let w := u.src.regular.ctx
  ⟨u.src.addHyp w a, u.tgt.addHyp w a, u.arrow.addHyp w a⟩

def eval (hs : Typed B.cube s interval) : HasType B Γ (.eval f s) A := by
  have a := u.arrow.openSection.atMember hs ⟨u.src.regular.ctx.wf, .truth⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at a
  exact a

def compare (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Holds B (.eq s t)) : TmEq B Γ (.eval f s) (.eval f t) A := by
  have a := u.arrow.evalPointEq hs ht ⟨e.context, .truth⟩ ⟨e.context, .truth⟩ e
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at a
  exact a

def boundary (hs : Typed B.cube s interval) (e : Holds B (boundary₁.atPoint s)) :
    TmEq B Γ (.eval f s) (ends x y s) A := by
  have t := Derivation.boundary u.arrow hs e
  simp only [ends, Tm.ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single, Ty.ps_id, Tm.ps_id] at t
  exact t

def start (hs : Typed B.cube s interval) (e : Holds B (.eq s zero)) :
    TmEq B Γ (.eval f s) x A :=
  let a : Holds B (.eq zero s) := ⟨e.context, e.proof.symm⟩
  let b : Holds B (boundary₁.atPoint s) := ⟨e.context, .inl a.proof (.eq hs typedOne)⟩
  (u.boundary hs b).trans ((endpointBranches u.src u.tgt hs b).betaL a)

def finish (hs : Typed B.cube s interval) (e : Holds B (.eq s one)) :
    TmEq B Γ (.eval f s) y A :=
  let b : Holds B (boundary₁.atPoint s) := ⟨e.context, .inr (.eq typedZero hs) e.proof⟩
  (u.boundary hs b).trans ((endpointBranches u.src u.tgt hs b).betaR e)

end Edge

end RSTT.Simplicial.Segal
