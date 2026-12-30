import Foundation.RSTT.Evaluation.Derived.Extension
import Foundation.RSTT.Evaluation.Derived.Pi

/-!
A + E admits the general shape-relative comparison. The same proof
is replayed with E restricted to ordinary variables by prepare.py.
All syntax and derivations here precede identity elimination.
-/
namespace RSTT.Evaluation

variable {S : Signature} {T : Theory S} {n k m : Nat} {B : Base T n}
  {I J : Cube S} {ψ : Shape I} {s t : Point S n}

structure Comparison (B : Base T n) {I : Cube S} (ψ : Shape I) (s t : Point S n) where
  hs : Typed B.cube s I
  ht : Typed B.cube t I
  p : Holds B (ψ.atPoint s)
  q : Holds B (ψ.atPoint t)
  e : Holds B (.eq s t)

namespace Comparison

def left (r : Comparison B ψ s t) : BaseMap (B.over ψ) B (.single s) := .member r.hs r.p
def right (r : Comparison B ψ s t) : BaseMap (B.over ψ) B (.single t) := .member r.ht r.q

/-- The base of the ordinary context induction. Abstract in the shape
variable, use E once and compute on each side. -/
def closed (r : Comparison B ψ s t)
    {a : Tm S (n+1) 0} {F : Ty S (n+1) 0} (d : HasType (B.over ψ) .nil a F)
    (h : TyEq B .nil (F.ps (.single s)) (F.ps (.single t))) :
    TmEq B .nil (a.ps (.single s)) (a.ps (.single t)) (F.ps (.single s)) :=
  let w := Derivation.nil (B := B) r.e.context
  let g := emptyData w (ψ := ψ) d.regular.out
  let b := Derivation.abortEq (genericMember w.wf (.empty I) (B := B))
    (d.restrict w.wf g.inclusion)
  let β {x : Point S n} := Derivation.extBeta (s := x) g.inclusion w g.family g.boundary d b
  let z := Derivation.evalPoint (.shapeLam w d) r.hs r.ht r.p r.q r.e h
  .trans (.sym (β r.hs r.p)) (.trans z (.eqConv (β r.ht r.q) (.tySym h)))

/-- Stage 1. The result type can grow during this recursion. Each step
removes one ordinary variable by abstracting both the body and its type. -/
def conditional (r : Comparison B ψ s t) {m : Nat} {Γ : Ctx S (n+1) m}
    {a : Tm S (n+1) m} {F : Ty S (n+1) m} (d : HasType (B.over ψ) Γ a F)
    (h : CtxEq B (Γ.ps (.single s)) (Γ.ps (.single t)))
    (c : TyEq B (Γ.ps (.single s)) (F.ps (.single s)) (F.ps (.single t))) :
    TmEq B (Γ.ps (.single s)) (a.ps (.single s)) (a.ps (.single t)) (F.ps (.single s)) :=
  match m, Γ with
  | _, .nil => r.closed d c
  | _, .snoc Δ A => by
    cases h with
    | snoc h x y e =>
      let g := Derivation.lam d.regular.ctx.openCtx.2 d
      let k := Derivation.piEq x e c
      let ih := r.conditional g h k
      let βs := (d.rebase r.left).expandLam
      let βt := (d.rebase r.right).expandLam
      let v := βt.changeCtx (CtxEq.snoc h x y e).fit
      exact .trans (.sym βs) (.trans ih.expandEq (.eqConv v (.tySym c)))

end Comparison

/-- Reindex the two context formations and the comparison of each
declaration in its left prefix. -/
def CtxEq.rebase {m : Nat} {Γ Δ : Ctx S n m} {D : Base T k} {ρ : PSub S n k}
    (h : CtxEq B Γ Δ) (u : BaseMap B D ρ) : CtxEq D (Γ.ps ρ) (Δ.ps ρ) :=
  match h with
  | .nil _ => .nil u.wf
  | .snoc h a b c => .snoc (h.rebase u) (a.rebase u) (b.rebase u) (c.rebase u)

/-- Exchange two independent shape variables, preserving both hypotheses. -/
def BaseMap.swapShapes (w : WF B.cube B.faces) (φ : Shape I) (χ : Shape J) :
    BaseMap ((B.over φ).over χ) ((B.over χ).over φ) (.ofRen Ren.exchange) := by
  let h := BaseMap.swapOver (B := B) w I χ
  let v := (BaseMap.enter (B := B.over χ) (BaseMap.enter (B := B) w χ).wf φ).wf
  refine ⟨h.typed, v, ?_⟩
  intro p i
  cases i with
  | here =>
    have q := bySlot (T := T) v (.there .here)
    rw [Shape.atPoint_subst] at q ⊢
    exact q
  | there i =>
    cases i with
    | here =>
      rw [Tope.subst_comp, Shape.atPoint_subst]
      exact bySlot v .here
    | there i => exact (h.faces p (.there i)).weaken v.head

namespace Comparison

variable {D : Base T k} {ρ : PSub S k (n+1)}

/-- Carry the point equality, including its original face assumptions,
under an independent shape binder. -/
def under (r : Comparison B ψ s t) (χ : Shape J) :
    Comparison (B.over χ) ψ (s.subst .weaken) (t.subst .weaken) :=
  let h := BaseMap.enter (B := B) r.e.context χ
  ⟨r.hs.subst h.typed, r.ht.subst h.typed, h.holdsAt r.p, h.holdsAt r.q, h.holds r.e⟩

def cross (r : Comparison B ψ s t) (u : BaseMap D (B.over ψ) ρ) (χ : Shape J) :
    BaseMap (D.over χ) ((B.over χ).over ψ)
      (PSub.comp (.lift ρ) (.ofRen Ren.exchange)) :=
  (u.over χ).comp (.swapShapes r.e.context ψ χ)

def crossCtx {Γ : Ctx S k m} (r : Comparison B ψ s t) (χ : Shape J)
    (h : CtxEq B (Γ.ps (PSub.comp ρ (.single s))) (Γ.ps (PSub.comp ρ (.single t)))) :
    CtxEq (B.over χ)
      ((Γ.ps .weaken).ps (PSub.comp (PSub.comp (.lift ρ) (.ofRen Ren.exchange))
        (.single (s.subst .weaken))))
      ((Γ.ps .weaken).ps (PSub.comp (PSub.comp (.lift ρ) (.ofRen Ren.exchange))
        (.single (t.subst .weaken)))) := by
  simp only [crossed_point, Ctx.weak_lift]
  exact h.rebase (.enter r.e.context χ)

/-- The first stage after an arbitrary point substitution. -/
def mapped {Γ : Ctx S k m} {a : Tm S k m} {F : Ty S k m}
    (r : Comparison B ψ s t) (d : HasType D Γ a F) (u : BaseMap D (B.over ψ) ρ)
    (h : CtxEq B (Γ.ps (PSub.comp ρ (.single s))) (Γ.ps (PSub.comp ρ (.single t))))
    (c : TyEq B (Γ.ps (PSub.comp ρ (.single s))) (F.ps (PSub.comp ρ (.single s)))
      (F.ps (PSub.comp ρ (.single t)))) :
    TmEq B (Γ.ps (PSub.comp ρ (.single s))) (a.ps (PSub.comp ρ (.single s)))
      (a.ps (PSub.comp ρ (.single t))) (F.ps (PSub.comp ρ (.single s))) := by
  simp only [← Ctx.ps_comp, ← Ty.ps_comp, ← Tm.ps_comp] at h c ⊢
  exact r.conditional (d.rebase u) h c

/-- Stage 2. Recurse on the original type formation, varying the map u.
The extension case first crosses its family binder. Restriction of that
comparison supplies exactly the fiber equality for the boundary term. -/
def formation {k n m : Nat} {D : Base T k} {B : Base T n} {Γ : Ctx S k m}
    {A : Ty S k m} {s t : Point S n} {ρ : PSub S k (n+1)}
    (r : Comparison B ψ s t) (d : IsType D Γ A) (u : BaseMap D (B.over ψ) ρ)
    (h : CtxEq B (Γ.ps (PSub.comp ρ (.single s))) (Γ.ps (PSub.comp ρ (.single t)))) :
    TyEq B (Γ.ps (PSub.comp ρ (.single s))) (A.ps (PSub.comp ρ (.single s)))
      (A.ps (PSub.comp ρ (.single t))) :=
  match d with
  | .unitF w => .tyRefl (.unitF (w.rebase (u.comp r.left)))
  | .pathF f a b =>
    let k := r.formation f u h
    .pathEq k (r.mapped a u h k) (r.mapped b u h k)
  | .piF a p =>
    let x := a.rebase (u.comp r.left)
    let y := a.rebase (u.comp r.right)
    let c := r.formation a u h
    .piEq x c (r.formation p u (.snoc h x y c))
  | .sigmaF a p =>
    let x := a.rebase (u.comp r.left)
    let y := a.rebase (u.comp r.right)
    let c := r.formation a u h
    .sigmaEq x c (r.formation p u (.snoc h x y c))
  | .extF j w f a => by
    have x := (r.under _).formation f (r.cross u _) (r.crossCtx _ h)
    have y := (r.under _).mapped a (r.cross u _) (r.crossCtx _ h) (x.restrict r.e.context j)
    simp only [crossed_point, Ctx.weak_lift] at x y
    exact .extEq j (w.rebase (u.comp r.left)) x y

def fiber {Γ : Ctx S (n+1) m} {A : Ty S (n+1) m} (r : Comparison B ψ s t)
    (d : IsType (B.over ψ) Γ A) (h : CtxEq B (Γ.ps (.single s)) (Γ.ps (.single t))) :
    TyEq B (Γ.ps (.single s)) (A.ps (.single s)) (A.ps (.single t)) :=
  r.formation d (.id (BaseMap.enter (B := B) r.e.context ψ).wf) h

/-- Stage 3. Produce the context comparison from left to right. -/
def telescope {m : Nat} {Γ : Ctx S (n+1) m} (r : Comparison B ψ s t)
    (w : WFContext (B.over ψ) Γ) : CtxEq B (Γ.ps (.single s)) (Γ.ps (.single t)) :=
  match w with
  | .nil _ => .nil r.e.context
  | .snoc w a =>
    let h := r.telescope w
    .snoc h (a.rebase r.left) (a.rebase r.right) (r.fiber a h)

end Comparison

/-- The conclusion and premises of C's general pointOn. Both Γ and F may
depend on the comparison point. No comparison hypotheses remain. -/
def admissible {Γ : Ctx S (n+1) m} {a : Tm S (n+1) m} {F : Ty S (n+1) m}
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))
    (d : HasType (B.over ψ) Γ a F) :
    TmEq B (Γ.ps (.single s)) (a.ps (.single s)) (a.ps (.single t)) (F.ps (.single s)) :=
  let r : Comparison B ψ s t := ⟨hs, ht, p, q, e⟩
  let w := d.regular
  let h := r.telescope w.ctx
  r.conditional d h (r.fiber w.out h)

end RSTT.Evaluation
