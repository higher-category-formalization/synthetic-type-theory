import Foundation.RSTT.Simplicial.Segal.Split.Section

/-!
# The two maps on strict extensions with fixed boundary (RS 5.21)
-/
namespace RSTT.Simplicial.Segal.Split

variable {decls : List (Arity sig)}
open RSTT RSTT.Ordinary RSTT.Simplicial
open RSTT.Simplicial.PrismRetract (triple)

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ Ψ Ω : TopeCtx sig n}
  {Γ : Ctx sig n m} {A : Ty sig n m} {a b f : Tm sig n m}
  {p q x y z s t u v w : Point sig n}

variable {k : Side} {B : Base (Language.mk theory decls) n} {g h : Tm sig n m}
  {I : Cube sig} {φ ψ : Shape I} {b₀ : Tm sig (n+1) m}


theorem hat_ps {l : Nat} (k : Side) (f : Tm sig n m) (σ : PSub sig n l) :
    (hat k f).ps σ.lift = hat k (f.ps σ) := by
  cases k <;> simp only [hat, paste, tree, six, small, large, Tree.run, le, triple,
    Tm.ps, Tm.weak_lift, Tope.subst, Point.subst, PSub.lift_zero]

theorem hat_sub {l : Nat} (k : Side) (f : Tm sig n m) (σ : TSub sig n m l) :
    (hat k f).sub (σ.ps .weaken) = hat k (f.sub σ) := by
  cases k <;> simp only [hat, paste, tree, six, small, large, Tree.run, Tm.sub, Tm.mixed]

theorem hat_at (k : Side) (f : Tm sig n m) (q : Point sig n) :
    (hat k f).ps (.single q) = paste k f q := by
  cases k <;> simp only [hat, paste, tree, six, small, large, Tree.run, le, triple,
    Tm.ps, Tm.ps_comp, PSub.weaken_single, Tm.ps_id, Tope.subst, Point.subst, PSub.single_zero]

def enterSmall (u : HasType B Γ f (smallFill k A h)) (K : Shape I) :
    HasType (B.over K) (Γ.ps .weaken) (f.ps .weaken)
      (smallFill k (A.ps .weaken) (h.ps .weaken)) := by
  have v := u.rebase (.enter u.regular.ctx.wf K)
  simp only [Judgment.ps, smallFill, Ty.ps, Tm.openSection, Tm.ps,
    Tm.weak_lift, Ty.ps_comp, PSub.weaken_lift, Point.subst, PSub.lift_zero] at v ⊢
  exact v

def enterBig (u : HasType B Γ f (bigFill k A h)) (K : Shape I) :
    HasType (B.over K) (Γ.ps .weaken) (f.ps .weaken)
      (bigFill k (A.ps .weaken) (h.ps .weaken)) := by
  have v := u.rebase (.enter u.regular.ctx.wf K)
  simp only [Judgment.ps, bigFill, Ty.ps, hat_ps, Ty.ps_comp, PSub.weaken_lift] at v ⊢
  exact v

theorem single (f : Tm sig n m) (p : Point sig n) :
    f.openSection.ps (.single p) = .eval f p := by
  simp only [Tm.openSection, Tm.ps, Tm.ps_comp, PSub.weaken_single, Tm.ps_id]
  rfl

def onRim (u : HasType B Γ f (smallFill k A h)) (hp : Typed B.cube p (power 3))
    (a : Holds B (k.rim.atPoint p)) : TmEq B Γ (.eval f p) (.eval h p) A := by
  have e := Derivation.boundary u hp a
  simp only [Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single,
    Ty.ps_id, Tm.ps_id] at e
  exact e

def onDomain (u : HasType B Γ f (bigFill k A h)) (hp : Typed B.cube p prismCube)
    (a : Holds B (k.domain.atPoint p)) : TmEq B Γ (.eval f p) (paste k h p) A := by
  have e := Derivation.boundary u hp a
  rw [hat_at, Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at e
  exact e

variable (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A))
include c d

def smallData : ExtensionData B Γ k.rim (simplex 3) (A.ps .weaken) h.openSection :=
  ⟨hornInSimplex 3 k.index, c.regular.ctx, c.rebase (.enter c.regular.ctx.wf _), d.openSection⟩

def bigData : ExtensionData B Γ k.domain box (A.ps .weaken) (hat k h) :=
  let w := c.regular.ctx
  let i := genericMember (B := B) w.wf k.domain
  ⟨k.inc, w, c.rebase (.enter w.wf _),
    (outside (c.rebase (.enter w.wf _)) (Diagram.enter d _) (.var 0) i.proof).typed⟩

/-- Check the boundary on each reachable leaf, including ties. -/
def boundary (u : HasType B Γ f (smallFill k A h)) (hq : Typed B.cube q prismCube)
    (e : Holds B (k.domain.atPoint q)) : TmEq B Γ (paste k f q) (paste k h q) A := by
  let b := k.inc.apply hq e.proof
  let l := inside c u hq b
  let r := outside c d hq e.proof
  apply localize _ (fit k hq) l.typed r.typed
  intro Ψ p i a
  have v := result b i a
  have o := rim hq v (inBox b i a) (e.proof.bind i.useAt)
  exact (l.compute i a).trans ((onRim (i.map u) v.typed ⟨i.wf, o⟩).trans (r.compute i a).sym)

omit d in
def body (u : HasType B Γ f (smallFill k A h)) :
    HasType (B.over box) (Γ.ps .weaken) (hat k f) (A.ps .weaken) :=
  let w := c.regular.ctx.wf
  (inside (c.rebase (.enter w _)) (enterSmall u _) (.var 0)
    (genericMember (B := B) w box).proof).typed

def boundaryBody (u : HasType B Γ f (smallFill k A h)) :
    TmEq (B.over k.domain) (Γ.ps .weaken) (hat k f) (hat k h) (A.ps .weaken) :=
  let w := c.regular.ctx.wf
  boundary (c.rebase (.enter w _)) (Diagram.enter d _) (enterSmall u _) (.var 0)
    (genericMember w k.domain)

def sectionTyped (u : HasType B Γ f (smallFill k A h)) :
    HasType B Γ (sectionMap k f) (bigFill k A h) :=
  (bigData c d).intro (body c u) (boundaryBody c d u)

def pullBoundary (u : HasType B Γ f (bigFill k A h)) (hp : Typed B.cube p (power 3))
    (a : Holds B (k.rim.atPoint p)) : TmEq B Γ (.eval f (diag k p)) (.eval h p) A :=
  let t := diagTyped k hp
  let v := diagRim hp a
  (onDomain u t v).trans (diagonal d hp a (outside c d t v.proof))

def pullTyped (u : HasType B Γ f (bigFill k A h)) : HasType B Γ (pull k f) (smallFill k A h) :=
  let w := c.regular.ctx.wf
  (smallData c d).intro
    (eval (enterBig u _) (diagTyped k (.var 0)) (diagMember k (.var 0) (genericMember w _)))
    (pullBoundary (c.rebase (.enter w _)) (Diagram.enter d _) (enterBig u _) (.var 0)
      (genericMember w _))

def sectionEval (u : HasType B Γ f (smallFill k A h)) (hp : Typed B.cube p prismCube)
    (e : Holds B (box.atPoint p)) : TmEq B Γ (.eval (sectionMap k f) p) (paste k f p) A := by
  have a := ((bigData c d).openIntro (body c u) (boundaryBody c d u)).atMember hp e
  simp only [Judgment.ps, single, Ty.ps_comp, PSub.weaken_single, Ty.ps_id, hat_at] at a
  exact a

def compute (u : HasType B Γ f (smallFill k A h)) (hp : Typed B.cube p (power 3))
    (a : Holds B ((simplex 3).atPoint p)) :
    TmEq B Γ (.eval (sectionMap k f) (diag k p)) (.eval f p) A :=
  let t := diagTyped k hp
  let v := diagMember k hp a
  (sectionEval c d u t v).trans (diagonal u hp a (inside c u t v.proof))

def equation (u : HasType B Γ f (smallFill k A h)) :
    TmEq B Γ (pull k (sectionMap k f)) f (smallFill k A h) := by
  let w := c.regular.ctx.wf
  have e := compute (c.rebase (.enter w _)) (Diagram.enter d _) (enterSmall u _) (.var 0)
    (genericMember (B := B) w (simplex 3))
  have r := pullBoundary (c.rebase (.enter w _)) (Diagram.enter d _)
    (enterBig (sectionTyped c d u) _) (.var 0) (genericMember (B := B) w k.rim)
  simp only [sectionMap, Tm.ps, hat_ps] at e r
  simp only [pull, sectionMap, Tm.ps, hat_ps]
  exact ((smallData c d).congr e r).trans (.sym (.extEta u))

end RSTT.Simplicial.Segal.Split
