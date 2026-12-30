import Foundation.RSTT.Ordinary.Combined

/-!
# Changing points in the classifying model

Generate equality of base maps by (2.2), pointOn, composition and
equivalence. Every intermediate map remembers all target faces.
This construction does not identify arbitrary maps into a constrained
face context solely from componentwise entailment.
-/

namespace RSTT.Classifying
open Ordinary
variable {S : Signature} {T : Language S}

variable {n k l m : Nat} {B : Base T n} {U : Base T k} {V : Base T l}
  {ρ η μ : PSub S n k} {σ τ : PSub S k l}

/-- The type and term comparisons are in the left dependent context. -/
structure Action (B : Base T n) (U : Base T k) (ρ η : PSub S n k) where
  left : BaseMap B U ρ
  right : BaseMap B U η
  ctx : ∀ {m} {Γ : Ctx S n m}, WFContext B Γ → CtxEq U (Γ.ps ρ) (Γ.ps η)
  ty : ∀ {m} {Γ : Ctx S n m} {A : Ty S n m}, IsType B Γ A →
    TyEq U (Γ.ps ρ) (A.ps ρ) (A.ps η)
  tm : ∀ {m} {Γ : Ctx S n m} {A : Ty S n m} {a : Tm S n m}, HasType B Γ a A →
    TmEq U (Γ.ps ρ) (a.ps ρ) (a.ps η) (A.ps ρ)

namespace Action

def symm (e : Action B U ρ η) : Action B U η ρ where
  left := e.right
  right := e.left
  ctx d := (e.ctx d).symm
  ty d := (.tySym (e.ty d) : TyEq ..).changeCtx (e.ctx d.regular.ctx).symm.fit
  tm d := (Derivation.eqConv (.sym (e.tm d)) (e.ty d.regular.out)).changeCtx
    (e.ctx d.regular.ctx).symm.fit

def trans (e : Action B U ρ η) (f : Action B U η μ) : Action B U ρ μ where
  left := e.left
  right := f.right
  ctx d := (e.ctx d).trans (f.ctx d)
  ty d := .tyTrans (e.ty d) ((f.ty d).changeCtx (e.ctx d.regular.ctx).fit)
  tm d := .trans (e.tm d) (.eqConv ((f.tm d).changeCtx (e.ctx d.regular.ctx).fit)
    (.tySym (e.ty d.regular.out)))

def rebaseCtx {m : Nat} {Γ Δ : Ctx S n m} (e : CtxEq B Γ Δ) (f : BaseMap B U ρ) :
    CtxEq U (Γ.ps ρ) (Δ.ps ρ) :=
  match e with
  | .nil _ => .nil f.wf
  | .snoc w a c h => .snoc (rebaseCtx w f) (a.rebase f) (c.rebase f) (h.rebase f)

def post (e : Action B U ρ η) (f : BaseMap U V σ) :
    Action B V (PSub.comp ρ σ) (PSub.comp η σ) where
  left := e.left.comp f
  right := e.right.comp f
  ctx d := by
    simpa only [Ctx.ps_comp] using rebaseCtx (e.ctx d) f
  ty d := by
    simpa only [Judgment.ps, Ctx.ps_comp, Ty.ps_comp] using (e.ty d).rebase f
  tm d := by
    simpa only [Judgment.ps, Ctx.ps_comp, Ty.ps_comp, Tm.ps_comp] using (e.tm d).rebase f

def pre (e : Action U V σ τ) (f : BaseMap B U ρ) :
    Action B V (PSub.comp ρ σ) (PSub.comp ρ τ) where
  left := f.comp e.left
  right := f.comp e.right
  ctx d := by
    simpa only [Ctx.ps_comp] using e.ctx (d.rebase f)
  ty d := by
    simpa only [Ctx.ps_comp, Ty.ps_comp] using e.ty (d.rebase f)
  tm d := by
    simpa only [Ctx.ps_comp, Ty.ps_comp, Tm.ps_comp] using e.tm (d.rebase f)

end Action

def BaseEq.action {n k : Nat} {B : Base T n} {U : Base T k} {ρ η : PSub S n k}
    (e : BaseEq B U ρ η) : Action B U ρ η :=
  match e with
  | .refl r => ⟨r, r, fun d => .refl (d.rebase r), fun d => .tyRefl (d.rebase r),
      fun d => .refl (d.rebase r)⟩
  | .symm h => h.action.symm
  | .trans h g => h.action.trans g.action
  | .comp h g => (h.action.post g.action.left).trans (g.action.pre h.action.right)
  | .point c => ⟨c.left, c.right, fun d => d.compareCtxWith c,
      fun d => d.compareWith (.id d.regular.ctx.wf) c, fun d => c.term d⟩

end RSTT.Classifying
