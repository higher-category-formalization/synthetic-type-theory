import Foundation.RSTT.Ordinary.PointBinder

/-!
Across an entailed point equality, the identity variable assignment
changes the dependent context. The comparison of declarations uses
object-level type equality. In particular, a path type needs (2.2)
on each endpoint.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m : Nat} {B : Base T n} {Γ : Ctx S n m}

variable {I : Cube S} {s t : Point S n}

def Derivation.compareTy (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t))
    {m : Nat} {Γ : Ctx S (n+1) m} {A : Ty S (n+1) m} (d : Derivation (B.up I) Γ (.ty A)) :
    Derivation B (Γ.ps (.single s)) (.te (A.ps (.single s)) (A.ps (.single t))) :=
  d.compareAlong (.id ((BaseMap.weaken (B := B) e.context I).wf)) hs ht e

/-- Shape-relative type comparison derived from term comparison.
The generic context may itself depend on the shape variable. -/
def Derivation.compareOn {ψ : Shape I} {Γ : Ctx S (n+1) m} {A : Ty S (n+1) m}
    (d : IsType (B.over ψ) Γ A) (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (u : Holds B (ψ.atPoint s)) (v : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t)) :
    TyEq B (Γ.ps (.single s)) (A.ps (.single s)) (A.ps (.single t)) :=
  d.compareWith (.id (BaseMap.enter (B := B) e.context ψ).wf) (.onShape hs ht u v e)

/-- Each comparison lives in the *left* prefix. Keep both formation
proofs so symmetry and transitivity are available before regularity. -/
inductive CtxEq {n : Nat} (B : Base T n) : {m : Nat} → Ctx S n m → Ctx S n m → Type where
  | nil : WF B.cube B.faces → CtxEq B .nil .nil
  | snoc {m : Nat} {Γ Θ : Ctx S n m} {A C : Ty S n m} :
      CtxEq B Γ Θ → Derivation B Γ (.ty A) → Derivation B Θ (.ty C) → Derivation B Γ (.te A C) →
      CtxEq B (Γ.snoc A) (Θ.snoc C)

def CtxEq.fit {m : Nat} {Γ Θ : Ctx S n m} (h : CtxEq B Γ Θ) : TypedSubst B Θ Γ Tm.var :=
  match h with
  | .nil wf => ⟨.nil wf, fun i => Fin.elim0 i⟩
  | .snoc h a _ e => h.fit.extendId a e

def CtxEq.refl {m : Nat} {Γ : Ctx S n m} (w : Derivation B Γ .ctx) : CtxEq B Γ Γ :=
  match w with
  | .nil wf => .nil wf
  | .snoc w a => .snoc (.refl w) a a (.tyRefl a)

def CtxEq.symm {m : Nat} {Γ Θ : Ctx S n m} (h : CtxEq B Γ Θ) : CtxEq B Θ Γ :=
  match h with
  | .nil wf => .nil wf
  | .snoc h a c e =>
    let r := h.symm
    .snoc r c a (.tySym (e.changeCtx r.fit))

def CtxEq.trans {m : Nat} {Γ Θ Λ : Ctx S n m} (h : CtxEq B Γ Θ) (k : CtxEq B Θ Λ) :
    CtxEq B Γ Λ :=
  match h, k with
  | .nil wf, .nil _ => .nil wf
  | .snoc h a _ e, .snoc k _ c f => .snoc (h.trans k) a c (.tyTrans e (f.changeCtx h.fit))

def Derivation.compareCtxWith {m : Nat} {Γ : Ctx S (n+1) m} {U : Base T (n+1)}
    (w : WFContext U Γ) (r : PointComparison B s t U) :
    CtxEq B (Γ.ps (.single s)) (Γ.ps (.single t)) :=
  match w with
  | .nil _ => .nil r.left.wf
  | .snoc w f => .snoc (w.compareCtxWith r) (f.rebase r.left)
      (f.rebase r.right) (f.compareWith (.id w.wf) r)

def Derivation.compareCtx (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t))
    {m : Nat} {Γ : Ctx S (n+1) m} (w : Derivation (B.up I) Γ .ctx) :
    CtxEq B (Γ.ps (.single s)) (Γ.ps (.single t)) :=
  w.compareCtxWith (.whole hs ht e)

/-- Compare all declarations over the shape in their left prefixes. -/
def Derivation.compareCtxOn {ψ : Shape I} {Γ : Ctx S (n+1) m} (w : WFContext (B.over ψ) Γ)
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (u : Holds B (ψ.atPoint s)) (v : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t)) :
    CtxEq B (Γ.ps (.single s)) (Γ.ps (.single t)) :=
  w.compareCtxWith (.onShape hs ht u v e)

def Derivation.cross (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t))
    {m : Nat} {Γ : Ctx S (n+1) m} (w : Derivation (B.up I) Γ .ctx) :
    TypedSubst B (Γ.ps (.single t)) (Γ.ps (.single s)) Tm.var :=
  (w.compareCtx hs ht e).fit

end RSTT.Ordinary
