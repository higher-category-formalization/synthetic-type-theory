import Foundation.RSTT.Simplicial.Covariant.RepresentablePaste

/-! Judgmental computation of the two cuts after pasting and the pasted lift after cutting. -/
namespace RSTT.Simplicial.Segal.Representable

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}

namespace Halves
variable (H : Halves B Γ A x y z f g h k u v)
include H

def beta (hs : Typed B.cube s interval) (ht : Typed B.cube t interval) :
    TmEq B Γ (run (join u v) s t) (pasteAt u v s t) A := by
  let P := startData H.low.base H.low.side
  let w := H.low.base.src.regular.ctx.wf
  let i := genericMember (B := B) w lo
  have e := (P.start.openIntro ((H.enter line).row (.var 0)).arrow
    ((H.enter lo).bottom (.var 0) ⟨i.context,i.proof.symm⟩)).atMember ht ⟨w,.truth⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, rowAt_ps, Tm.ps_comp, rows, hom_ps, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at e
  have q := Derivation.evalEq e hs ⟨w,.truth⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at q
  exact q.trans (H.rowBeta hs ht)

def cancelDiag : TmEq B Γ k (diag (join u v)) (hom A x z) := by
  let i := H.enter line
  let s : Typed (B.over line).cube (.var 0) interval := .var 0
  let w := i.low.base.src.regular.ctx.wf
  have a := (i.beta s s).trans (((i.pieces s s).betaL ⟨w, leRefl s⟩).trans (i.low.diagonalEq s))
  rw [← join_ps] at a
  exact (Derivation.extEta H.low.diag.arrow).trans
    ((homData H.low.diag.src H.low.diag.tgt).congr a.sym
      (H.low.diag.arrow.openBoundary H.low.base.src.regular.ctx.wf))

def cancelBelow : TmEq B Γ u (below (join u v)) (hom₂ A f g k) := by
  let i := H.enter triangle
  let w := H.low.base.src.regular.ctx.wf
  let r := genericMember (B := B) w triangle
  let p : Typed (B.over triangle).cube (.var 0) (power 2) := .var 0
  have e := i.low.triangle.evalPointEq (.pair p.fst p.snd) p
    (triangleMember r.context r.proof) r ⟨r.context,.symm (.eta p)⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at e
  have a := (i.beta p.fst p.snd).trans (((i.pieces p.fst p.snd).betaL r).trans e)
  rw [← join_ps] at a
  exact (Derivation.extEta H.low.triangle).trans
    ((triangleData H.low.base H.low.side H.low.diag).congr a.sym
      (H.low.triangle.openBoundary w))

def cancelPair : TmEq B Γ (.pair k u) (.pair (diag (join u v)) (below (join u v)))
    (composites A x z f g) :=
  (triangleFamily H.low.base H.low.side).pairCongr H.cancelDiag
    (by rw [triangles_inst]; exact H.cancelBelow)

end Halves

namespace SquareLift
variable (L : SquareLift B Γ A x y z f g d)
include L

def halves : Halves B Γ A x y z f g (top d) (diag d) (below d) (above d) :=
  ⟨⟨L.first,L.second,L.across,L.lowerFace⟩,⟨idEdge L.first.src,L.high,L.across,L.upperFace⟩⟩

def belowBeta (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (p : Deriv theory B.cube B.faces (le t s)) :
    TmEq B Γ (.eval (below d) (.pair s t)) (run d s t) A := by
  have a := (Diagram.openBeta L.first.src.regular.ctx
    ((L.enter triangle).value (.fst (.var 0)) (.snd (.var 0)))).atMember (.pair hs ht)
      (triangleMember L.first.src.regular.ctx.wf p)
  simp only [Judgment.ps, Tm.openSection, run, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at a
  let w := L.first.src.regular.ctx.wf
  let r := L.slide (.fst (.pair hs ht)) (.snd (.pair hs ht)) ht ⟨w,.betaSnd hs ht⟩
  let q := (L.row ht).compare (.fst (.pair hs ht)) hs ⟨w,.betaFst hs ht⟩
  exact a.trans (r.trans q)

def aboveBeta (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (p : Deriv theory B.cube B.faces (le s t)) :
    TmEq B Γ (.eval (above d) (.pair t s)) (run d s t) A := by
  have a := (Diagram.openBeta L.first.src.regular.ctx
    ((L.enter triangle).value (.snd (.var 0)) (.fst (.var 0)))).atMember (.pair ht hs)
      (triangleMember L.first.src.regular.ctx.wf p)
  simp only [Judgment.ps, Tm.openSection, run, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at a
  let w := L.first.src.regular.ctx.wf
  let r := L.slide (.snd (.pair ht hs)) (.fst (.pair ht hs)) ht ⟨w,.betaFst ht hs⟩
  let q := (L.row ht).compare (.snd (.pair ht hs)) hs ⟨w,.betaSnd ht hs⟩
  exact a.trans (r.trans q)

def add {p : Tope sig n} (hp : Form B.cube p) :
    SquareLift (B.add p) Γ A x y z f g d :=
  ⟨L.first.add hp,L.second.add hp,L.square.addHyp L.first.src.regular.ctx hp⟩

def pasteCancel (hs : Typed B.cube s interval) (ht : Typed B.cube t interval) :
    TmEq B Γ (pasteAt (below d) (above d) s t) (run d s t) A := by
  let w := L.first.src.regular.ctx.wf
  let i := leForm ht hs
  let j := leForm hs ht
  let p := L.add i
  let q := L.add j
  exact .localEq ⟨w,leTotal ht hs⟩ (L.halves.pieces hs ht).paste (L.value hs ht)
    (((p.halves.pieces hs ht).betaL ⟨w.cons i,.hyp .here i⟩).trans (p.belowBeta hs ht (.hyp .here i)))
    (((q.halves.pieces hs ht).betaR ⟨w.cons j,.hyp .here j⟩).trans (q.aboveBeta hs ht (.hyp .here j)))

def rowCancel (ht : Typed B.cube t interval) :
    TmEq B Γ (.eval d t) (rowAt (below d) (above d) t) (hom A x (.eval g t)) := by
  let w := L.first.src.regular.ctx.wf
  let a := L.row ht
  have e := (L.enter line).pasteCancel (.var 0)
    (ht.subst (BaseMap.enter (B := B) w line).typed)
  have i : (below d).ps PSub.weaken = below (d.ps PSub.weaken) := by
    simp only [below, run, Tm.ps, Tm.ps_comp, PSub.weaken_lift]; rfl
  have j : (above d).ps PSub.weaken = above (d.ps PSub.weaken) := by
    simp only [above, run, Tm.ps, Tm.ps_comp, PSub.weaken_lift]; rfl
  rw [← i, ← j] at e
  exact (Derivation.extEta a.arrow).trans
    ((homData a.src a.tgt).congr e.sym (a.arrow.openBoundary w))

def cancel : TmEq B Γ d (join (below d) (above d)) (squares A x f g) := by
  let w := L.first.src.regular.ctx.wf
  have e := (L.enter line).rowCancel (.var 0)
  have i : (below d).ps PSub.weaken = below (d.ps PSub.weaken) := by
    simp only [below, run, Tm.ps, Tm.ps_comp, PSub.weaken_lift]; rfl
  have j : (above d).ps PSub.weaken = above (d.ps PSub.weaken) := by
    simp only [above, run, Tm.ps, Tm.ps_comp, PSub.weaken_lift]; rfl
  rw [← i, ← j] at e
  exact (Derivation.extEta L.square).trans
    ((startData L.first L.second).start.congr e (L.square.openBoundary w))

end SquareLift
end RSTT.Simplicial.Segal.Representable
