import Foundation.RSTT.Simplicial.Segal.Composition
import Foundation.RSTT.Ordinary.Derived.Extension.ProductOrder

/-!
# Restriction to parametrized faces

An equality on a face can be pulled back along any point of that face,
including a point depending on the new shape coordinate.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

variable {I J : Cube sig} {K : Shape I} {D₀ : Shape J}
  {p q : Point sig (n+1)} {b c : Tm sig (n+1) m}

abbrev atP (f : Tm sig n m) (p : Point sig (n+1)) := Tm.eval (f.ps .weaken) p

def changePoint (p : Point sig (n+1)) : PSub sig (n+1) (n+1) :=
  Fin.cases p PSub.weaken

theorem weak_change (p : Point sig (n+1)) : PSub.comp PSub.weaken (changePoint p) = PSub.weaken :=
  rfl

theorem open_change (f : Tm sig n m) (p : Point sig (n+1)) :
    f.openSection.ps (changePoint p) = atP f p := by
  rw [Tm.openSection, Tm.ps, Tm.ps_comp, weak_change]
  rfl

def faceEq (w : WF B.cube B.faces)
    (e : TmEq (B.over D₀) (Γ.ps .weaken) b c (A.ps .weaken))
    (t : Typed (B.over K).cube p J) (a : Holds (B.over K) (D₀.atPoint p)) :
    TmEq (B.over K) (Γ.ps .weaken) (b.ps (changePoint p)) (c.ps (changePoint p)) (A.ps .weaken) := by
  have d : BaseMap (B.over D₀) (B.over K) (changePoint p) := (BaseMap.enter w K).assign t a
  have r := e.rebase d
  simp only [Judgment.ps, Ctx.ps_comp, Ty.ps_comp, weak_change] at r
  exact r

def onFace (w : WF B.cube B.faces)
    (u : HasType (B.over D₀) (Γ.ps .weaken) b (A.ps .weaken))
    (t : Typed (B.over K).cube p J) (a : Holds (B.over K) (D₀.atPoint p)) :
    HasType (B.over K) (Γ.ps .weaken) (b.ps (changePoint p)) (A.ps .weaken) :=
  (faceEq w (.refl u) t a).regular.out.2.1

def compareFace {V : Shape J} {a : Tm sig (n+1) m}
    (u : HasType B Γ f (.ext V D₀ (A.ps .weaken) a))
    (hp : Typed (B.over K).cube p J) (hq : Typed (B.over K).cube q J)
    (r : Holds (B.over K) (D₀.atPoint p)) (s : Holds (B.over K) (D₀.atPoint q))
    (e : Holds (B.over K) (.eq p q)) :
    TmEq (B.over K) (Γ.ps .weaken) (atP f p) (atP f q) (A.ps .weaken) := by
  have v := u.rebase (.enter u.regular.ctx.wf K)
  simp only [Judgment.ps, Ty.ps] at v
  have z := v.evalPointEq hp hq r s e
  rw [Ty.ps_comp _ PSub.weaken, PSub.weaken_lift, ← Ty.ps_comp, Ty.ps_comp _ PSub.weaken (.single p), PSub.weaken_single, Ty.ps_id] at z
  exact z

abbrev diagP : Point sig (n+1) := .pair (.var 0) (.var 0)

def diagMember (w : WF B.cube B.faces) (U : Shape interval) :
    Holds (B.over U) (diagonal.atPoint diagP) :=
  let t : Typed (B.over U).cube (.var 0) interval := .var 0
  ⟨(BaseMap.enter w U).wf, .trans (.betaSnd t t) (.symm (.betaFst t t))⟩

def diagInTriangle : Shape.Inclusion theory diagonal triangle :=
  (Shape.Inclusion.unionLeft diagonal horn₂₁).trans rimIn

def diagonalEdge (f : Tm sig n m) : Tm sig n m := .extLam line (atP f diagP)

theorem diagonalEdge_sub (f : Tm sig n m) (σ : TSub sig n m l) :
    (diagonalEdge f).sub σ = diagonalEdge (f.sub σ) := by
  simp only [diagonalEdge, atP, Tm.sub, Tm.mixed]

def filler (A : Ty sig n m) (f g : Tm sig n m) : Ty sig n m :=
  .ext horn₂₁ triangle (A.ps .weaken) (elbow f g)

theorem filler_sub (A : Ty sig n m) (f g : Tm sig n m) (σ : TSub sig n m l) :
    (filler A f g).sub σ = filler (A.sub σ) (f.sub σ) (g.sub σ) := by
  rw [filler, Ty.sub, ← Ty.mixed, elbow_sub]
  rfl

def fillerData (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) :
    ExtensionData B Γ horn₂₁ triangle (A.ps .weaken) (elbow f g) :=
  let w := u.src.regular.ctx
  ⟨horn₂₁InSimplex, w, u.src.regular.out.rebase (.enter w.wf triangle), (horn u v).typed⟩

def diagonalBody (d : HasType B Γ k (filler A f g)) :
    HasType (B.over line) (Γ.ps .weaken) (atP k diagP) (A.ps .weaken) := by
  let w := d.regular.ctx.wf
  let t : Typed (B.over line).cube diagP (power 2) := .pair (.var 0) (.var 0)
  have q := onFace w d.openSection t (includeMember diagInTriangle t (diagMember w line))
  rw [open_change] at q
  exact q

def diagonalBoundary (u : Edge B Γ A x y f) (v : Edge B Γ A y z g)
    (d : HasType B Γ k (filler A f g)) :
    TmEq (B.over boundary₁) (Γ.ps .weaken) (atP k diagP)
      (ends (x.ps .weaken) (z.ps .weaken) (.var 0)) (A.ps .weaken) := by
  let w := u.src.regular.ctx.wf
  let p := d.openBoundary w
  refine (endpoints u.src v.tgt).unique ((diagonalBody d).restrict w (homData u.src v.tgt).inclusion) ?_ ?_
  · let t : Typed (B.over lo).cube (.var 0) interval := .var 0
    let a := genericMember (B := B) w lo
    let i : Holds (B.over lo) (south.atPoint diagP) :=
      ⟨a.context, .trans (.betaSnd t t) a.proof.symm⟩
    have e := faceEq w ((p.restrict w (.unionRight east south)).trans (horn u v).second) (.pair t t) i
    rw [open_change, Tm.ps, Tm.ps_comp, weak_change] at e
    exact e.trans ((u.enter lo).start (.fst (.pair t t)) ⟨a.context, .trans (.betaFst t t) a.proof.symm⟩)
  · let t : Typed (B.over hi).cube (.var 0) interval := .var 0
    let a := genericMember (B := B) w hi
    let i : Holds (B.over hi) (east.atPoint diagP) :=
      ⟨a.context, .trans (.betaFst t t) a.proof⟩
    have e := faceEq w ((p.restrict w (.unionLeft east south)).trans (horn u v).first) (.pair t t) i
    rw [open_change, Tm.ps, Tm.ps_comp, weak_change] at e
    exact e.trans ((v.enter hi).finish (.snd (.pair t t)) ⟨a.context, .trans (.betaSnd t t) a.proof⟩)

def diagonalTyped (u : Edge B Γ A x y f) (v : Edge B Γ A y z g)
    (d : HasType B Γ k (filler A f g)) :
    Edge B Γ A x z (diagonalEdge k) :=
  ⟨u.src, v.tgt, (homData u.src v.tgt).intro (diagonalBody d) (diagonalBoundary u v d)⟩

end RSTT.Simplicial.Segal
