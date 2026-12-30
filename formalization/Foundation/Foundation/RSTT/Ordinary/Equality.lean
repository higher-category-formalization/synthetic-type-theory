import Foundation.RSTT.Ordinary.Tuples

/-!
# Substitution of equals into equalities

The two endpoints may be reindexed by different assignments. The type
of the result always uses the assignment on the left. Symmetry and
transitivity of assignments therefore require conversion at every slot.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat}
  {B U V : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ υ : TSub S n m l} {μ ν : TSub S n l k}
  {A C : Ty S n m} {a b : Tm S n m}

def Derivation.tyEqCongr (e : TyEq B Γ A C) (h : Related B Γ U Θ σ τ) :
    TyEq U Θ (A.sub σ) (C.sub τ) :=
  .tyTrans (h.lhs e) (e.regular.out.2.typeCongr h)

def Derivation.tmEqCongr (e : TmEq B Γ a b A) (h : Related B Γ U Θ σ τ) :
    TmEq U Θ (a.sub σ) (b.sub τ) (A.sub σ) :=
  .trans (h.lhs e) (e.regular.out.2.2.termCongr h)

def Related.symm (h : Related B Γ U Θ σ τ) (w : WFContext B Γ) : Related B Γ U Θ τ σ :=
  ⟨h.faces, h.right, h.left, fun i =>
    .eqConv (.sym (h.vars i)) ((w.lookup i).typeCongr h)⟩

def Related.trans (h : Related B Γ U Θ σ τ) (g : Related B Γ U Θ τ υ)
    (w : WFContext B Γ) : Related B Γ U Θ σ υ :=
  ⟨h.faces, h.left, g.right, fun i =>
    .trans (h.vars i) (.eqConv (g.vars i) (.tySym ((w.lookup i).typeCongr h)))⟩

def Related.comp (h : Related B Γ U Θ σ τ) (g : Related U Θ V Ω μ ν) :
    Related B Γ V Ω (TSub.comp σ μ) (TSub.comp τ ν) where
  faces := h.faces.comp g.faces
  left := h.left.compose g.faces g.left
  right := h.right.compose g.faces g.right
  vars i := by
    rw [← Ty.sub_comp]
    exact (h.vars i).tmEqCongr g

end RSTT.Ordinary
