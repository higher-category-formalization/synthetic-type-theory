import Pilot.Substitution

/-!
Across an entailed point equality, the identity variable assignment
changes the dependent context. The comparison of declarations uses
object-level type equality. In particular, a path type needs (2.2)
on each endpoint.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m : Nat} {B : Base n} {Γ : Ctx n m}

variable {I : Cube sig} {s t : Point sig n}

@[simp] theorem J.sub_id (z : J n m) : z.sub Tm.var = z := by
  cases z <;> simp [sub]

def D.changeCtx {Θ : Ctx n m} {z : J n m} (d : D B Γ z)
    (h : Fits B Γ Θ Tm.var) : D B Θ z := by
  have a := d.replace h
  rw [J.sub_id] at a
  exact a

def Fits.extendId {Θ : Ctx n m} {A C : Ty n m}
    (h : Fits B Γ Θ Tm.var) (f : D B Θ (.ty C)) (e : D B Θ (.te C A)) :
    Fits B (Γ.snoc A) (Θ.snoc C) Tm.var := by
  have a := h.lift (A := A) (.snoc h.target f) (by rw [Ty.sub_id]; exact e)
  rw [Sub.lift_id] at a
  exact a

def D.compareTy (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t))
    {m : Nat} {Γ : Ctx (n+1) m} {A : Ty (n+1) m} (d : D (B.up I) Γ (.ty A)) :
    D B (Γ.ps (.single s)) (.te (A.ps (.single s)) (A.ps (.single t))) :=
  match d with
  | .unitF w => .tyRefl (.unitF (w.rebase (.single e.regular.1 hs)))
  | .pathF f a b => .pathEq (f.compareTy hs ht e) (.point hs ht e a) (.point hs ht e b)
  | .piF a p =>
    .piEq (a.rebase (.single e.regular.1 hs)) (a.compareTy hs ht e) (p.compareTy hs ht e)
  | .sigmaF a p =>
    .sigmaEq (a.rebase (.single e.regular.1 hs)) (a.compareTy hs ht e) (p.compareTy hs ht e)

/-- Each comparison lives in the *left* prefix. Keep both formation
proofs so symmetry and transitivity are available before regularity. -/
inductive CtxEq {n : Nat} (B : Base n) : {m : Nat} → Ctx n m → Ctx n m → Type where
  | nil : WF B.cube B.faces → CtxEq B .nil .nil
  | snoc {m : Nat} {Γ Θ : Ctx n m} {A C : Ty n m} :
      CtxEq B Γ Θ → D B Γ (.ty A) → D B Θ (.ty C) → D B Γ (.te A C) →
      CtxEq B (Γ.snoc A) (Θ.snoc C)

def CtxEq.fit {m : Nat} {Γ Θ : Ctx n m} (h : CtxEq B Γ Θ) : Fits B Θ Γ Tm.var :=
  match h with
  | .nil wf => ⟨.nil wf, fun i => Fin.elim0 i⟩
  | .snoc h a _ e => h.fit.extendId a e

def CtxEq.refl {m : Nat} {Γ : Ctx n m} (w : D B Γ .ctx) : CtxEq B Γ Γ :=
  match w with
  | .nil wf => .nil wf
  | .snoc w a => .snoc (.refl w) a a (.tyRefl a)

def CtxEq.symm {m : Nat} {Γ Θ : Ctx n m} (h : CtxEq B Γ Θ) : CtxEq B Θ Γ :=
  match h with
  | .nil wf => .nil wf
  | .snoc h a c e =>
    let r := h.symm
    .snoc r c a (.tySym (e.changeCtx r.fit))

def CtxEq.trans {m : Nat} {Γ Θ Λ : Ctx n m} (h : CtxEq B Γ Θ) (k : CtxEq B Θ Λ) :
    CtxEq B Γ Λ :=
  match h, k with
  | .nil wf, .nil _ => .nil wf
  | .snoc h a _ e, .snoc k _ c f => .snoc (h.trans k) a c (.tyTrans e (f.changeCtx h.fit))

def D.compareCtx (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t))
    {m : Nat} {Γ : Ctx (n+1) m} (w : D (B.up I) Γ .ctx) :
    CtxEq B (Γ.ps (.single s)) (Γ.ps (.single t)) :=
  match w with
  | .nil _ => .nil e.regular.1
  | .snoc w f => .snoc (w.compareCtx hs ht e) (f.rebase (.single e.regular.1 hs))
      (f.rebase (.single e.regular.1 ht)) (f.compareTy hs ht e)

def D.cross (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t))
    {m : Nat} {Γ : Ctx (n+1) m} (w : D (B.up I) Γ .ctx) :
    Fits B (Γ.ps (.single t)) (Γ.ps (.single s)) Tm.var :=
  (w.compareCtx hs ht e).fit

end Pilot
