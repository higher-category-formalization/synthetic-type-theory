import Foundation.RSTT.Simplicial.TriangleRetract
import Foundation.RSTT.Simplicial.Covariant.DiscreteProducts

/-!
# RS 7.3

Use the open-ended version of discreteness on each vertical slice.
The extension on the square has its bottom and right edge prescribed.
The triangle is a retract over those two edges, by RS 3.6.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

variable {q : Tm sig (n+1) m}

/-- A term given on the initial vertex agrees there with its value at zero. -/
def atInitial (w : WFContext B Γ) (b : HasType (B.over lo) (Γ.ps .weaken) q Y) :
    TmEq (B.over lo) (Γ.ps .weaken) q ((q.ps (.single zero)).ps .weaken) Y := by
  let k := BaseMap.enter (B := B) w.wf lo
  let t := genericMember (B := B) w.wf lo
  have v := b.rebase (k.over lo)
  rw [Judgment.ps, Ctx.weak_lift] at v
  have e := Derivation.pointOn (.var 0) typedZero t ⟨t.context, .refl typedZero⟩
    ⟨t.context, t.proof.symm⟩ v
  rw [Ctx.ps_comp, PSub.weaken_single, Ctx.ps_id, Tm.point_reopen, Ty.point_reopen] at e
  rw [Tm.point_ps]
  exact e

def localBody (d : Witness B Γ (isLocal A))
    (b : HasType (B.over lo) (Γ.ps .weaken) q (A.ps .weaken)) :
    Contr B Γ (.ext lo line (A.ps .weaken) q) := by
  let w := d.typed.regular.ctx
  have x := b.atMember typedZero ⟨w.wf, .refl typedZero⟩
  rw [Judgment.ps, Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at x
  exact (localAt d x).convertContr (.extEq ⟨.truth⟩ w
    (.tyRefl ((constantLine x).start.family)) (atInitial w b).sym)

namespace Corner
open TriangleRetract

def product (h : ExtensionData B Γ horn₂₁ square Y q) :
    ProductExtension B Γ .direct hi line lo line horn₂₁ Y q := by
  refine ⟨h, ⟨.truth⟩, ⟨.truth⟩, ⟨.inl (.left (.hyp .here (hi.product line).form))
    (.eq Square.ht typedZero)⟩, ⟨.inr (.eq Square.hs typedOne)
    (.symm (.right (.hyp .here (line.product lo).form)))⟩, ?_⟩
  refine ⟨.casesOr (.hyp .here horn₂₁.form) ?_ ?_⟩
  · exact .inl (.conj (.hyp .here (.eq Square.hs typedOne)) .truth) (line.product lo).form
  · exact .inr (hi.product line).form (.conj .truth (.symm (.hyp .here (.eq Square.ht typedZero))))

def squareContr (d : Witness B Γ (isLocal A))
    (h : ExtensionData B Γ horn₂₁ square (A.ps .weaken) q) (ax : Relative.Funext B Γ hi line) :
    Contr B Γ (.ext horn₂₁ square (A.ps .weaken) q) := by
  let j := product h
  let r := h.ctx.wf
  have t := d.typed.rebase (.enter r line)
  rw [Judgment.ps, isLocal_ps] at t
  have k : (A.ps .weaken).ps (ProductOrder.direct (U := interval) (V := interval)).pairSub =
      (A.ps .weaken).ps .weaken := by rw [Ty.ps_comp, Ty.ps_comp]; rfl
  refine (JudgmentalRetract.mk j.iso.forward j.iso.backward j.iso.left).contract
    (j.outerData.contract (ax.atFamily .here j.outerData) ?_)
  simp only [ProductExtension.innerTy, k]
  exact localBody t.witness (by rw [← k]; exact j.innerData.boundary)

def widen (f : Tm sig n m) : Tm sig n m :=
  extend (.extLam triangle f.openSection)

def widened (h : ExtensionData B Γ horn₂₁ square (A.ps .weaken) q)
    (a : HasType B Γ f (.ext horn₂₁ triangle (A.ps .weaken) q)) :
    TmEq (B.over triangle) (Γ.ps .weaken)
      (TriangleRetract.paste ((Tm.extLam triangle f.openSection).ps .weaken) (.var 0))
      f.openSection (A.ps .weaken) :=
  let w := h.ctx
  let r := Derivation.shapeLam w a.openSection
  let b := TriangleRetract.branches (Diagram.enter r triangle) (.var 0)
  (b.betaR (genericMember w.wf triangle)).trans (Diagram.openBeta w a.openSection)

def embed (h : ExtensionData B Γ horn₂₁ square (A.ps .weaken) q)
    (a : HasType B Γ f (.ext horn₂₁ triangle (A.ps .weaken) q)) :
    HasType B Γ (widen f) (.ext horn₂₁ square (A.ps .weaken) q) :=
  let w := h.ctx
  let r := Derivation.shapeLam w a.openSection
  let b := TriangleRetract.branches (Diagram.enter r square) (.var 0)
  h.intro b.paste (((widened h a).restrict w.wf horn₂₁InSimplex).trans (a.openBoundary w.wf))

def cut (h : ExtensionData B Γ horn₂₁ triangle (A.ps .weaken) q)
    (a : HasType B Γ f (.ext horn₂₁ square (A.ps .weaken) q)) :
    HasType B Γ (restrict f) (.ext horn₂₁ triangle (A.ps .weaken) q) :=
  h.intro (a.openSection.restrict h.ctx.wf inclusion) (a.openBoundary h.ctx.wf)

def cancel (h : ExtensionData B Γ horn₂₁ square (A.ps .weaken) q)
    (a : HasType B Γ f (.ext horn₂₁ triangle (A.ps .weaken) q)) :
    TmEq B Γ (restrict (widen f)) f (.ext horn₂₁ triangle (A.ps .weaken) q) :=
  let w := h.ctx
  let b := TriangleRetract.branches (Diagram.enter (Derivation.shapeLam w a.openSection) square) (.var 0)
  let e := h.openIntro b.paste (((widened h a).restrict w.wf horn₂₁InSimplex).trans (a.openBoundary w.wf))
  let r := (e.restrict w.wf inclusion).trans (widened h a)
  (a.regular.out.openExt.congr r ((embed h a).openBoundary w.wf)).trans (.sym (.extEta a))

def retract (a : IsType B Γ A)
    (b : HasType (B.over horn₂₁) (Γ.ps .weaken) q (A.ps .weaken)) :
    JudgmentalRetract B Γ (.ext horn₂₁ triangle (A.ps .weaken) q)
      (.ext horn₂₁ square (A.ps .weaken) q) (.lam (widen (.var 0))) (.lam (restrict (.var 0))) := by
  let w := a.regular.ctx
  let L := Derivation.extF horn₂₁InSimplex w (a.rebase (.enter w.wf triangle)) b
  let R := Derivation.extF (horn₂₁InSimplex.trans inclusion) w (a.rebase (.enter w.wf square)) b
  let x := L.newest
  let y := R.newest
  have h := R.wk L
  have k := L.wk R
  have t := x
  have v := y
  simp only [Judgment.sub, Ty.sub, ← Ty.mixed] at h k t v
  refine .ofBodies ?_ ?_ ?_
  · simp only [Ty.sub, ← Ty.mixed]; exact embed h.openExt t
  · simp only [Ty.sub, ← Ty.mixed]; exact cut k.openExt v
  · simp only [restrict_sub, Ty.sub, ← Ty.mixed]; exact cancel h.openExt t

end Corner

def discreteSegal (d : Witness B Γ (isDiscrete A)) (ax : Relative.Funext B Γ hi line) :
    Witness B Γ (isSegal A) := by
  let t := d.typed.regular.out.openPi.1
  let p := Diagram.form horn₂₁ t
  have v := p.newest
  rw [Ty.diagram_sub] at v
  have s := (localOfDiscrete d).wk p
  rw [isLocal_sub] at s
  let a : IsType B (Γ.snoc (.diagram horn₂₁ A)) (A.sub TSub.shift) := t.wk p
  let k := Corner.retract a v.openSection
  apply fromGeneric t
  exact k.contract (Corner.squareContr s k.retraction.regular.out.openPi.1.openExt
    ⟨fun i z => ax.atFamily (aboveTrans (.next .here) i) z⟩)

end RSTT.Simplicial.Segal
