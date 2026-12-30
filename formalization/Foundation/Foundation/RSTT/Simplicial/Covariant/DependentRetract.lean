import Foundation.RSTT.Simplicial.Covariant.DependentFold

/-! Restriction to the triangle is a judgmental retraction over the prescribed horn. -/
namespace RSTT.Simplicial.Segal.DependentTriangle

variable {decls : List (Arity sig)}
open Ordinary TriangleRetract

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {x y u v f g : Tm sig n m}
  {a b q : Tm sig (n+1) m} {σ : TSub sig n m l}
  {s t : Point sig n}

def spread (g : Tm sig n m) := TriangleRetract.paste (g.ps .weaken) (.var 0)

theorem spread_sub (g : Tm sig n m) (σ : TSub sig n m l) :
    (spread g).sub (σ.ps .weaken) = spread (g.sub σ) := by
  simp only [spread,TriangleRetract.paste,Tm.sub,Tm.mixed]

variable (p : IsType B (Γ.snoc A) P) (h : HasType B Γ g (.diagram triangle A))

include h in
def spreadTyped : HasType (B.over square) (Γ.ps .weaken) (spread g) (A.ps .weaken) :=
  (TriangleRetract.branches (Diagram.enter h square) (.var 0)).paste

include h in
def spreadEq : TmEq (B.over triangle) (Γ.ps .weaken) (spread g) g.openSection (A.ps .weaken) :=
  (TriangleRetract.branches (Diagram.enter h triangle) (.var 0)).betaR
    (genericMember h.regular.ctx.wf triangle)

variable (bdy : HasType (B.over horn₂₁) (Γ.ps .weaken) b (through P g.openSection))

include p h

def change : TyEq (B.over triangle) (Γ.ps .weaken)
    (through P (spread g)) (through P g.openSection) :=
  (p.rebase (.enter h.regular.ctx.wf triangle)).fiberEq (spreadEq h)

include bdy in
def wide : ExtensionData B Γ horn₂₁ square (through P (spread g)) b :=
  let w := h.regular.ctx
  ⟨horn₂₁InSimplex.trans inclusion,w,
    (p.rebase (.enter w.wf square)).instantiate (spreadTyped h).regular.ctx (spreadTyped h),
    .conv bdy (.tySym ((change p h).restrict w.wf horn₂₁InSimplex))⟩

def body (d : Input B Γ P g f b) :
    HasType (B.over square) (Γ.ps .weaken) (spread f) (through P (spread g)) :=
  (folded (p.rebase (.enter h.regular.ctx.wf square)) (Diagram.enter h square)
    (enter d square) (.var 0)).paste

def bodyEq (d : Input B Γ P g f b) :
    TmEq (B.over triangle) (Γ.ps .weaken) (spread f) f.openSection (through P (spread g)) :=
  (folded (p.rebase (.enter h.regular.ctx.wf triangle)) (Diagram.enter h triangle)
    (enter d triangle) (.var 0)).betaR (genericMember h.regular.ctx.wf triangle)

def boundary (d : Input B Γ P g f b) :
    TmEq (B.over horn₂₁) (Γ.ps .weaken) (spread f) b (through P (spread g)) :=
  let w := h.regular.ctx.wf
  ((bodyEq p h d).restrict w horn₂₁InSimplex).trans
    (.eqConv (d.openBoundary w) (.tySym ((change p h).restrict w horn₂₁InSimplex)))

def embed (d : Input B Γ P g f b) :
    HasType B Γ (TriangleRetract.extend f) (.ext horn₂₁ square (through P (spread g)) b) :=
  (wide p h d.regular.out.openExt.boundary).intro (body p h d) (boundary p h d)

include bdy in
def narrow (d : HasType B Γ f (.ext horn₂₁ square (through P (spread g)) b)) :
    Input B Γ P g (TriangleRetract.restrict f) b :=
  let w := h.regular.ctx
  let a := (p.rebase (.enter w.wf triangle)).instantiate h.openSection.regular.ctx h.openSection
  let k : ExtensionData B Γ horn₂₁ triangle (through P g.openSection) b := ⟨horn₂₁InSimplex,w,a,bdy⟩
  k.intro (.conv (d.openSection.restrict w.wf inclusion) (change p h))
    (.eqConv (d.openBoundary w.wf) ((change p h).restrict w.wf horn₂₁InSimplex))

def cancel (d : Input B Γ P g f b) :
    TmEq B Γ (TriangleRetract.restrict (TriangleRetract.extend f)) f
      (.ext horn₂₁ triangle (through P g.openSection) b) :=
  let w := h.regular.ctx.wf
  let k := d.regular.out.openExt
  let e := (wide p h k.boundary).openIntro (body p h d) (boundary p h d)
  let t := (e.restrict w inclusion).trans (bodyEq p h d)
  (k.congr (.eqConv t (change p h)) (.eqConv ((embed p h d).openBoundary w)
    ((change p h).restrict w horn₂₁InSimplex))).trans (.sym (.extEta d))

include bdy in
def retract :
    JudgmentalRetract B Γ (.ext horn₂₁ triangle (through P g.openSection) b)
      (.ext horn₂₁ square (through P (spread g)) b)
      (.lam (TriangleRetract.extend (.var 0))) (.lam (TriangleRetract.restrict (.var 0))) := by
  let w := h.regular.ctx
  let a := (p.rebase (.enter w.wf triangle)).instantiate h.openSection.regular.ctx h.openSection
  let L : IsType B Γ (.ext horn₂₁ triangle (through P g.openSection) b) :=
    Derivation.extF horn₂₁InSimplex w a bdy
  let R := (wide p h bdy).form
  have x := L.newest
  have y := R.newest
  have z := h.wk L
  have u := h.wk R
  have k := L.wk R
  simp only [Judgment.sub, Ty.diagram_sub] at z u
  simp only [Judgment.sub, Ty.sub, through_sub, spread_sub, Tm.openSection_sub] at x y k
  refine .ofBodies ?_ ?_ ?_
  · simp only [Ty.sub, through_sub, spread_sub]
    exact embed (familyWk p L) z x
  · simp only [Ty.sub, through_sub, Tm.openSection_sub]
    exact narrow (familyWk p R) u k.openExt.boundary y
  · simp only [restrict_sub, Ty.sub, through_sub, Tm.openSection_sub]
    exact cancel (familyWk p L) z x

end RSTT.Simplicial.Segal.DependentTriangle
