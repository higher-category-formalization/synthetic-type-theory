import Foundation.RSTT.Simplicial.Segal.Triangles

/-!
# The square made from two copies of a triangle

For fixed t the row s ↦ C(max(s,t),min(s,t)) goes from f(t) to
g(t). Both halves use the given triangle. The syntax uses disjunction
elimination, with no max or min operation on points.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}
variable {s t r : Point sig n} {I : Cube sig} {K : Shape I}

def mirror (k : Tm sig n m) (s t : Point sig n) : Tm sig n m :=
  .glue (le t s) (le s t) (.eval k (.pair s t)) (.eval k (.pair t s))

def sweep (k : Tm sig n m) (t : Point sig n) : Tm sig n m :=
  .extLam line (mirror (k.ps .weaken) (.var 0) (t.subst .weaken))

theorem mirror_ps (k : Tm sig n m) (s t : Point sig n) (ρ : PSub sig n l) :
    (mirror k s t).ps ρ = mirror (k.ps ρ) (s.subst ρ) (t.subst ρ) := rfl

theorem sweep_ps (k : Tm sig n m) (t : Point sig n) (ρ : PSub sig n l) :
    (sweep k t).ps ρ = sweep (k.ps ρ) (t.subst ρ) := by
  rw [sweep, Tm.ps, mirror_ps, Tm.ps_comp, PSub.weaken_lift,
    Point.subst_comp, PSub.weaken_lift, sweep, Tm.ps_comp, Point.subst_comp]
  rfl

namespace TwoCell

variable (d : TwoCell B Γ A x y z f g h k)
include d

def pieces (hs : Typed B.cube s interval) (ht : Typed B.cube t interval) :
    Branches B Γ (le t s) (le s t) (.eval k (.pair s t)) (.eval k (.pair t s)) A := by
  let w := d.triangle.regular.ctx
  let i := leForm ht hs
  let j := leForm hs ht
  refine ⟨⟨w.wf, leTotal ht hs⟩, d.base.src.regular.out,
    (d.add i).value (.hyp .here i), (d.add j).value (.hyp .here j), ?_⟩
  let U := B.add (.conj (le t s) (le s t))
  let p : Holds U (.conj (le t s) (le s t)) := bySlot (w.wf.cons (.conj i j)) .here
  let e := leAntisymm p.proof.left p.proof.right
  have q := (d.add (.conj i j)).triangle.evalPointEq (.pair hs ht) (.pair ht hs)
    (triangleMember (B := U) p.context p.proof.left)
    (triangleMember (B := U) p.context p.proof.right) ⟨p.context, .pairCongr hs ht e.symm e⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at q
  exact q

def sweepBoundary (ht : Typed B.cube t interval) :
    TmEq (B.over boundary₁) (Γ.ps .weaken)
      (mirror (k.ps .weaken) (.var 0) (t.subst .weaken))
      (ends ((f.eval t).ps .weaken) ((g.eval t).ps .weaken) (.var 0)) (A.ps .weaken) := by
  let w := d.triangle.regular.ctx.wf
  let hh (K : Shape interval) : Typed (B.over K).cube (t.subst .weaken) interval :=
    ht.subst (BaseMap.enter (B := B) w K).typed
  refine (endpoints (d.base.eval ht) (d.side.eval ht)).unique
    ((d.enter boundary₁).pieces (.var 0) (hh boundary₁)).paste ?_ ?_
  · let i := genericMember (B := B) w lo
    let v : Typed (B.over lo).cube (.var 0) interval := .var 0
    let p := Deriv.relCongr (S := sig) () i.proof (.refl (hh lo)) (lower (hh lo))
    exact ((d.enter lo).pieces v (hh lo)).betaR ⟨i.context, p⟩ |>.trans
      ((d.enter lo).bottom (hh lo) v i.proof.symm)
  · let i := genericMember (B := B) w hi
    let v : Typed (B.over hi).cube (.var 0) interval := .var 0
    let p := Deriv.relCongr (S := sig) () (.refl (hh hi)) i.proof.symm (upper (hh hi))
    exact ((d.enter hi).pieces v (hh hi)).betaL ⟨i.context, p⟩ |>.trans
      ((d.enter hi).right v (hh hi) i.proof)

def sweepBody (ht : Typed B.cube t interval) :
    HasType (B.over line) (Γ.ps .weaken)
      (mirror (k.ps .weaken) (.var 0) (t.subst .weaken)) (A.ps .weaken) :=
  let w := d.triangle.regular.ctx.wf
  ((d.enter line).pieces (.var 0) (ht.subst (BaseMap.enter w line (B := B)).typed)).paste

def sweepEdge (ht : Typed B.cube t interval) :
    Edge B Γ A (.eval f t) (.eval g t) (sweep k t) :=
  let a := d.base.eval ht
  let b := d.side.eval ht
  ⟨a, b, (homData a b).intro (d.sweepBody ht) (d.sweepBoundary ht)⟩

def sweepBeta (hs : Typed B.cube s interval) (ht : Typed B.cube t interval) :
    TmEq B Γ (.eval (sweep k t) s) (mirror k s t) A := by
  let u := d.sweepEdge ht
  let a := homData u.src u.tgt
  have v := Derivation.extBeta a.inclusion a.ctx a.family a.boundary
    (d.sweepBody ht) (d.sweepBoundary ht) hs ⟨a.ctx.wf, .truth⟩
  rw [mirror_ps, Tm.ps_comp, Point.subst_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id, Point.subst_id] at v
  exact v

end TwoCell
end RSTT.Simplicial.Segal
