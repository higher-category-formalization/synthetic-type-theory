import Foundation.RSTT.Simplicial.Segal.Homotopies

/-!
# Triangles at variable points

Read all three faces on arbitrary local equations. This also works
when the ambient context contains additional membership assumptions.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}
variable {s t r : Point sig n} {I : Cube sig} {K : Shape I}

theorem hom₂_ps (A : Ty sig n m) (f g h : Tm sig n m) (ρ : PSub sig n l) :
    (hom₂ A f g h).ps ρ = hom₂ (A.ps ρ) (f.ps ρ) (g.ps ρ) (h.ps ρ) := by
  simp only [hom₂, frame, paste, elbow, Ty.ps, Tm.ps, Ty.ps_comp, Tm.ps_comp, PSub.weaken_lift]
  rfl

theorem isSegal_ps (A : Ty sig n m) (ρ : PSub sig n l) :
    (isSegal A).ps ρ = isSegal (A.ps ρ) := by
  simp only [isSegal, atSource, atMiddle, atTarget, atArrow, Ty.isContr, Ty.cone,
    Ty.fromPoint, composites, triangles, Ty.ps, Tm.ps, hom_ps, hom₂_ps, Ty.mixed, Tm.mixed]
  rfl

structure TwoCell (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (x y z f g h k : Tm sig n m) where
  base : Edge B Γ A x y f
  side : Edge B Γ A y z g
  diag : Edge B Γ A x z h
  triangle : HasType B Γ k (hom₂ A f g h)

def chosenCell (q : HasType B Γ c (isSegal A)) (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) :
    TwoCell B Γ A x y z f g (comp c x y z f g) (cell c x y z f g) :=
  ⟨u, v, composeEdge q u v, composeCell q u v⟩

def triangleMember (w : WF B.cube B.faces) (p : Deriv theory B.cube B.faces (le t s)) :
    Holds B (triangle.atPoint (.pair s t)) :=
  let a := leSides p.form
  ⟨w, .relCongr (S := sig) () (.symm (.betaSnd a.2 a.1)) (.symm (.betaFst a.2 a.1)) p⟩

namespace TwoCell

variable (d : TwoCell B Γ A x y z f g h k)
include d

def enter (K : Shape I) : TwoCell (B.over K) (Γ.ps .weaken) (A.ps .weaken)
    (x.ps .weaken) (y.ps .weaken) (z.ps .weaken) (f.ps .weaken) (g.ps .weaken)
    (h.ps .weaken) (k.ps .weaken) :=
  ⟨d.base.enter K, d.side.enter K, d.diag.enter K, by
    rw [← hom₂_ps]
    exact d.triangle.rebase (.enter d.base.src.regular.ctx.wf K)⟩

def add {p : Tope sig n} (a : Form B.cube p) : TwoCell (B.add p) Γ A x y z f g h k :=
  ⟨d.base.add a, d.side.add a, d.diag.add a, d.triangle.addHyp d.base.src.regular.ctx a⟩

def value (p : Deriv theory B.cube B.faces (le t s)) :
    HasType B Γ (.eval k (.pair s t)) A := by
  let a := leSides p.form
  have e := d.triangle.openSection.atMember (.pair a.2 a.1)
    (triangleMember (B := B) d.triangle.regular.ctx.wf p)
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at e
  exact e

def bottom (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Deriv theory B.cube B.faces (.eq t zero)) :
    TmEq B Γ (.eval k (.pair s t)) (.eval f s) A := by
  let w := d.triangle.regular.ctx.wf
  let b := (boundary d.base d.side d.diag).second
  let i := Shape.Inclusion.unionRight east south (T := theory)
  let j := Shape.Inclusion.unionRight diagonal horn₂₁ (T := theory)
  let v := ((d.triangle.openBoundary w).restrict w j).trans b
  let p : Holds B (south.atPoint (.pair s t)) := ⟨w, .trans (.betaSnd hs ht) e⟩
  have r := ((v.restrict w i).trans (horn d.base d.side).second).atMember (.pair hs ht) p
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at r
  exact r.trans (d.base.compare (.fst (.pair hs ht)) hs ⟨w, .betaFst hs ht⟩)

def right (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Deriv theory B.cube B.faces (.eq s one)) :
    TmEq B Γ (.eval k (.pair s t)) (.eval g t) A := by
  let w := d.triangle.regular.ctx.wf
  let b := (boundary d.base d.side d.diag).second
  let i := Shape.Inclusion.unionLeft east south (T := theory)
  let j := Shape.Inclusion.unionRight diagonal horn₂₁ (T := theory)
  let v := ((d.triangle.openBoundary w).restrict w j).trans b
  let p : Holds B (east.atPoint (.pair s t)) := ⟨w, .trans (.betaFst hs ht) e⟩
  have r := ((v.restrict w i).trans (horn d.base d.side).first).atMember (.pair hs ht) p
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at r
  exact r.trans (d.side.compare (.snd (.pair hs ht)) ht ⟨w, .betaSnd hs ht⟩)

def diagonalEq (hs : Typed B.cube s interval) :
    TmEq B Γ (.eval k (.pair s s)) (.eval h s) A := by
  let w := d.triangle.regular.ctx.wf
  let b := (boundary d.base d.side d.diag).first
  let j := Shape.Inclusion.unionLeft diagonal horn₂₁ (T := theory)
  let v := ((d.triangle.openBoundary w).restrict w j).trans b
  let p : Holds B (diagonal.atPoint (.pair s s)) :=
    ⟨w, .trans (.betaSnd hs hs) (.symm (.betaFst hs hs))⟩
  have r := v.atMember (.pair hs hs) p
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at r
  exact r.trans (d.diag.compare (.fst (.pair hs hs)) hs ⟨w, .betaFst hs hs⟩)

end TwoCell
end RSTT.Simplicial.Segal
