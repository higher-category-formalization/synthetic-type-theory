import Foundation.RSTT.Simplicial.Covariant.Covariance

/-!
# Reading a lift in a representable (RS 8.13)

The height coordinate runs along g. At height t a lift is an arrow
from x to g(t). Its bottom is f and its left side is constant.
-/
namespace RSTT.Simplicial.Segal.Representable

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}

def rows (A : Ty sig n m) (x g : Tm sig n m) :=
  hom (A.ps .weaken) (x.ps .weaken) g.openSection

def squares (A : Ty sig n m) (x f g : Tm sig n m) :=
  liftAt (rows A x g) f

theorem through_outgoing (A : Ty sig n m) (x g : Tm sig n m) :
    through (outgoing A x) g.openSection = rows A x g := by
  rw [through, outgoing, hom_ps, hom_sub, Ty.mixed, Tm.mixed]
  change hom (((A.ps .weaken).sub TSub.shift).sub (TSub.one g.openSection))
    (((x.ps .weaken).sub TSub.shift).sub (TSub.one g.openSection)) g.openSection = _
  rw [Ty.drop_inst, Tm.drop_inst]
  rfl

theorem squares_sub (A : Ty sig n m) (x f g : Tm sig n m) (σ : TSub sig n m l) :
    (squares A x f g).sub σ = squares (A.sub σ) (x.sub σ) (f.sub σ) (g.sub σ) := by
  rw [squares, liftAt_sub, rows, hom_sub, Tm.openSection_sub, ← Ty.mixed, ← Tm.mixed]
  rfl

theorem squares_ps {j : Nat} (A : Ty sig n m) (x f g : Tm sig n m) (ρ : PSub sig n j) :
    (squares A x f g).ps ρ = squares (A.ps ρ) (x.ps ρ) (f.ps ρ) (g.ps ρ) := by
  simp only [squares, liftAt, rows, hom_ps, Tm.openSection, Ty.ps, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_lift]
  rfl

def startData (U : Edge B Γ A x y f) (V : Edge B Γ A y z g) :
    Along B Γ (rows A x g) f (hom A x z) := by
  have e : HasType B Γ f (fiberAt (outgoing A x) y) := by
    rw [fiberAt, outgoing_inst]; exact U.arrow
  have t := edgeAlong (outForm U.src) V e
  rw [through_outgoing, fiberAt, outgoing_inst] at t
  exact t

def squaresForm (U : Edge B Γ A x y f) (V : Edge B Γ A y z g) :
    IsType B Γ (squares A x f g) := (startData U V).start.form

def run (d : Tm sig n m) (s t : Point sig n) := (d.eval t).eval s

def diag (d : Tm sig n m) := Tm.extLam line (run (d.ps .weaken) (.var 0) (.var 0))

def below (d : Tm sig n m) := Tm.extLam triangle (run (d.ps .weaken) fstP sndP)

def above (d : Tm sig n m) := Tm.extLam triangle (run (d.ps .weaken) sndP fstP)

def top (d : Tm sig n m) := Tm.eval d one

theorem diag_ps {j : Nat} (d : Tm sig n m) (ρ : PSub sig n j) :
    (diag d).ps ρ = diag (d.ps ρ) := by
  simp only [diag, run, Tm.ps, Tm.ps_comp, PSub.weaken_lift]
  rfl

structure SquareLift (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (x y z f g d : Tm sig n m) where
  first : Edge B Γ A x y f
  second : Edge B Γ A y z g
  square : HasType B Γ d (squares A x f g)

namespace SquareLift
variable (L : SquareLift B Γ A x y z f g d)
include L

def enter (K : Shape I) : SquareLift (B.over K) (Γ.ps .weaken) (A.ps .weaken)
    (x.ps .weaken) (y.ps .weaken) (z.ps .weaken) (f.ps .weaken) (g.ps .weaken) (d.ps .weaken) :=
  ⟨L.first.enter K, L.second.enter K, by
    rw [← squares_ps]
    exact L.square.rebase (.enter L.first.src.regular.ctx.wf K)⟩

def sub (e : TypedSubst B Γ Δ σ) : SquareLift B Δ (A.sub σ) (x.sub σ) (y.sub σ)
    (z.sub σ) (f.sub σ) (g.sub σ) (d.sub σ) :=
  ⟨L.first.sub e, L.second.sub e, by rw [← squares_sub]; exact L.square.replace e⟩

def row (ht : Typed B.cube t interval) : Edge B Γ A x (.eval g t) (.eval d t) := by
  have e := L.square.openSection.atMember ht ⟨L.first.src.regular.ctx.wf, .truth⟩
  simp only [Judgment.ps, rows, hom_ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at e
  exact ⟨L.first.src,L.second.eval ht,e⟩

def row_eq (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (p : Holds B (.eq s t)) :
    TmEq B Γ (.eval d s) (.eval d t) (hom A x (.eval g s)) := by
  have e := L.square.evalPointEq hs ht ⟨p.context,.truth⟩ ⟨p.context,.truth⟩ p
  simp only [rows, hom_ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single,
    Ty.ps_id, Tm.ps_id] at e
  exact e

def value (hs : Typed B.cube s interval) (ht : Typed B.cube t interval) :
    HasType B Γ (run d s t) A := (L.row ht).eval hs

def bottom (hs : Typed B.cube s interval) (ht : Typed B.cube t interval)
    (e : Holds B (.eq t zero)) : TmEq B Γ (run d s t) (.eval f s) A := by
  have r := Derivation.boundary L.square ht ⟨e.context,e.proof.symm⟩
  simp only [rows, hom_ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single,
    Ty.ps_id, Tm.ps_id] at r
  have a := Derivation.evalEq r hs ⟨e.context, .truth⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at a
  exact a

def high : Edge B Γ A x z (top d) :=
  ⟨L.first.src,L.second.tgt, (startData L.first L.second).atOne L.square⟩

def across : Edge B Γ A x z (diag d) := by
  let w := L.first.src.regular.ctx.wf
  let i := genericMember (B := B) w lo
  let j := genericMember (B := B) w hi
  exact edgeIntro L.first.src L.second.tgt ((L.enter line).value (.var 0) (.var 0))
    (((L.enter lo).row (.var 0)).start (.var 0) ⟨i.context,i.proof.symm⟩)
    ((((L.enter hi).row (.var 0)).finish (.var 0) j).trans ((L.second.enter hi).finish (.var 0) j))

def diagBeta (hs : Typed B.cube s interval) :
    TmEq B Γ (.eval (diag d) s) (run d s s) A := by
  have a := (Diagram.openBeta L.first.src.regular.ctx ((L.enter line).value (.var 0) (.var 0))).atMember hs
    (show Holds B (line.atPoint s) from ⟨L.first.src.regular.ctx.wf,.truth⟩)
  simp only [Judgment.ps, Tm.openSection, run, Tm.ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single, Ty.ps_id, Tm.ps_id] at a
  exact a

end SquareLift
end RSTT.Simplicial.Segal.Representable
