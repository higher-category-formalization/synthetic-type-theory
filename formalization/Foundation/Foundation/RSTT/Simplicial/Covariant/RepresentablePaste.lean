import Foundation.RSTT.Simplicial.Covariant.RepresentableCut

/-!
# Gluing along the chosen diagonal (RS 8.13)

The two triangles may differ. On the overlap their evaluations are
compared through the common diagonal, using local point comparison.
-/
namespace RSTT.Simplicial.Segal.Representable

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}

def pasteAt (u v : Tm sig n m) (s t : Point sig n) : Tm sig n m :=
  .glue (le t s) (le s t) (.eval u (.pair s t)) (.eval v (.pair t s))

def rowAt (u v : Tm sig n m) (t : Point sig n) : Tm sig n m :=
  .extLam line (pasteAt (u.ps .weaken) (v.ps .weaken) (.var 0) (t.subst .weaken))

def join (u v : Tm sig n m) : Tm sig n m :=
  .extLam line (rowAt (u.ps .weaken) (v.ps .weaken) (.var 0))

theorem pasteAt_ps (u v : Tm sig n m) (s t : Point sig n) (ρ : PSub sig n l) :
    (pasteAt u v s t).ps ρ = pasteAt (u.ps ρ) (v.ps ρ) (s.subst ρ) (t.subst ρ) := rfl

theorem rowAt_ps (u v : Tm sig n m) (t : Point sig n) (ρ : PSub sig n l) :
    (rowAt u v t).ps ρ = rowAt (u.ps ρ) (v.ps ρ) (t.subst ρ) := by
  simp only [rowAt, pasteAt_ps, Tm.ps, Tm.ps_comp, Point.subst_comp, PSub.weaken_lift]
  rfl

theorem join_ps (u v : Tm sig n m) (ρ : PSub sig n l) :
    (join u v).ps ρ = join (u.ps ρ) (v.ps ρ) := by
  simp only [join, Tm.ps, rowAt_ps, Tm.ps_comp, PSub.weaken_lift]
  rfl

theorem join_sub (u v : Tm sig n m) (σ : TSub sig n m l) :
    (join u v).sub σ = join (u.sub σ) (v.sub σ) := by
  simp only [join, rowAt, pasteAt, Tm.sub, Tm.mixed]

structure Halves (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (x y z f g h k u v : Tm sig n m) where
  low : TwoCell B Γ A x y z f g k u
  high : TwoCell B Γ A x x z (identity x) h k v

namespace Halves
variable (H : Halves B Γ A x y z f g h k u v)
include H

def enter (K : Shape I) : Halves (B.over K) (Γ.ps .weaken) (A.ps .weaken)
    (x.ps .weaken) (y.ps .weaken) (z.ps .weaken) (f.ps .weaken) (g.ps .weaken)
    (h.ps .weaken) (k.ps .weaken) (u.ps .weaken) (v.ps .weaken) :=
  ⟨H.low.enter K, by rw [← identity_ps]; exact H.high.enter K⟩

def pieces (hs : Typed B.cube s interval) (ht : Typed B.cube t interval) :
    Branches B Γ (le t s) (le s t) (.eval u (.pair s t)) (.eval v (.pair t s)) A := by
  let w := H.low.base.src.regular.ctx
  let i := leForm ht hs
  let j := leForm hs ht
  refine ⟨⟨w.wf, leTotal ht hs⟩, H.low.base.src.regular.out,
    (H.low.add i).value (.hyp .here i), (H.high.add j).value (.hyp .here j), ?_⟩
  let D := B.add (.conj (le t s) (le s t))
  let p : Holds D (.conj (le t s) (le s t)) := bySlot (w.wf.cons (.conj i j)) .here
  let e := leAntisymm p.proof.left p.proof.right
  let r := H.low.add (.conj i j)
  let a := H.high.add (.conj i j)
  have q := r.triangle.evalPointEq (.pair hs ht) (.pair hs hs)
    (triangleMember (B := D) p.context p.proof.left)
    (triangleMember (B := D) p.context (leRefl hs)) ⟨p.context, .pairCongr hs ht (.refl hs) e⟩
  have q' := a.triangle.evalPointEq (.pair ht hs) (.pair hs hs)
    (triangleMember (B := D) p.context p.proof.right)
    (triangleMember (B := D) p.context (leRefl hs)) ⟨p.context, .pairCongr ht hs e (.refl hs)⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at q q'
  exact (q.trans (r.diagonalEq hs)).trans (q'.trans (a.diagonalEq hs)).sym

def row (ht : Typed B.cube t interval) : Edge B Γ A x (.eval g t) (rowAt u v t) := by
  let w := H.low.base.src.regular.ctx.wf
  let hh (K : Shape interval) : Typed (B.over K).cube (t.subst .weaken) interval :=
    ht.subst (BaseMap.enter (B := B) w K).typed
  refine edgeIntro H.low.base.src (H.low.side.eval ht)
    ((H.enter line).pieces (.var 0) (hh line)).paste ?_ ?_
  · let i := genericMember (B := B) w lo
    let a : Typed (B.over lo).cube (.var 0) interval := .var 0
    let p := Deriv.relCongr (S := sig) () i.proof (.refl (hh lo)) (lower (hh lo))
    exact (((H.enter lo).pieces a (hh lo)).betaR ⟨i.context,p⟩).trans
      (((H.enter lo).high.bottom (hh lo) a i.proof.symm).trans
        (idBeta (H.enter lo).low.base.src (hh lo)))
  · let i := genericMember (B := B) w hi
    let a : Typed (B.over hi).cube (.var 0) interval := .var 0
    let p := Deriv.relCongr (S := sig) () (.refl (hh hi)) i.proof.symm (upper (hh hi))
    exact (((H.enter hi).pieces a (hh hi)).betaL ⟨i.context,p⟩).trans
      ((H.enter hi).low.right a (hh hi) i.proof)

def rowBeta (hs : Typed B.cube s interval) (ht : Typed B.cube t interval) :
    TmEq B Γ (.eval (rowAt u v t) s) (pasteAt u v s t) A := by
  let w := H.low.base.src.regular.ctx
  have z : HasType (B.over line) (Γ.ps .weaken)
      (pasteAt (u.ps .weaken) (v.ps .weaken) (.var 0) (t.subst .weaken)) (A.ps .weaken) :=
    ((H.enter line).pieces (.var 0) (ht.subst (BaseMap.enter (B := B) w.wf line).typed)).paste
  have b := (Diagram.openBeta w z).atMember hs ⟨w.wf,.truth⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, pasteAt_ps, Tm.ps_comp, Ty.ps_comp, Point.subst_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id, Point.subst_id] at b
  exact b

def bottom (ht : Typed B.cube t interval) (e : Holds B (.eq t zero)) :
    TmEq B Γ (rowAt u v t) f (hom A x (.eval g t)) := by
  let w := H.low.base.src.regular.ctx.wf
  let R := H.enter line
  let i := BaseMap.enter (B := B) w line
  let a := ht.subst i.typed
  let b : Typed (B.over line).cube (.var 0) interval := .var 0
  let q : Holds (B.over line) (.eq (t.subst .weaken) zero) := i.holds e
  let p := Deriv.relCongr (S := sig) () q.proof.symm (.refl b) (lower b)
  let T := R.pieces b a
  let h := (T.betaL ⟨q.context,p⟩).trans (R.low.bottom b a q.proof)
  let D := H.row ht
  let u₀ := D.arrow.openBoundary w
  let d := (R.rowBeta b a)
  have j := d.trans h
  rw [← rowAt_ps] at j
  let z := (homData D.src D.tgt).congr j u₀
  let k := H.low.side.start ht e
  have c : TyEq B Γ (hom A x (.eval g t)) (hom A x y) := by
    let X := outForm H.low.base.src
    rw [← outgoing_inst, ← outgoing_inst]
    exact X.fiberEq k
  exact (Derivation.extEta D.arrow).trans
    (z.trans (.sym (.extEta (.conv H.low.base.arrow (.tySym c)))))

def typed : HasType B Γ (join u v) (squares A x f g) := by
  let i := genericMember (B := B) H.low.base.src.regular.ctx.wf lo
  exact (startData H.low.base H.low.side).start.intro
    ((H.enter line).row (.var 0)).arrow ((H.enter lo).bottom (.var 0) ⟨i.context,i.proof.symm⟩)

end Halves
end RSTT.Simplicial.Segal.Representable
