import Foundation.RSTT.Simplicial.Segal.Overlaps

/-!
# The tetrahedron with its strict boundary
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j : Tm sig n m} {σ : TSub sig n m l}

theorem upperFace_ps (c f g h u v : Tm sig n m) (ρ : PSub sig n l) :
    (upperFace c f g h u v).ps ρ =
    upperFace (c.ps ρ) (f.ps ρ) (g.ps ρ) (h.ps ρ) (u.ps ρ) (v.ps ρ) := by
  simp only [upperFace, middleAt, Tm.ps, middle_ps, Tm.ps_comp, PSub.weaken_lift]
  rfl

theorem lowerFace_ps (c f g h u v : Tm sig n m) (ρ : PSub sig n l) :
    (lowerFace c f g h u v).ps ρ =
    lowerFace (c.ps ρ) (f.ps ρ) (g.ps ρ) (h.ps ρ) (u.ps ρ) (v.ps ρ) := by
  simp only [lowerFace, middleAt, Tm.ps, middle_ps, Tm.ps_comp, PSub.weaken_lift]
  rfl

namespace Triple
open Shell

variable (D : Triple B Γ A x y z w f g h a b u v c)
include D

def shell : Shell B Γ A x y z w f g h a b (longEdge c f g h u v)
    u v (upperFace c f g h u v) (lowerFace c f g h u v) :=
  ⟨D.first, D.last, ⟨D.first.diag, D.last.side, D.lineEdge, D.upperTyped⟩,
    ⟨D.first.base, D.last.diag, D.lineEdge, D.lowerTyped⟩⟩

def tetraBody : HasType (B.over (simplex 3)) (Γ.ps .weaken)
    (middleAt c f g h u v s t r) (A.ps .weaken) :=
  let i := genericMember (B := B) D.segal.regular.ctx.wf (simplex 3)
  (D.enter _).value (.snd (.fst (.var 0))) (leTrans i.proof.left i.proof.right)

def outerBoundary :
    TmEq (B.over ends3) (Γ.ps .weaken) (middleAt c f g h u v s t r)
      (baseFaces u v) (A.ps .weaken) := by
  let W := D.segal.regular.ctx.wf
  let e := (genericMember (B := B) W (face 3 3)).proof
  let q := (genericMember (B := B) W (face 3 0)).proof
  exact D.shell.outerPatch.unique (D.tetraBody.restrict W
    (.fromUnion (faceInSimplex 3 3) (faceInSimplex 3 0)))
    ((D.enter _).low e.left.right (.snd (.var 0)) e.right.symm)
    ((D.enter _).high (.fst (.fst (.var 0))) q.left.left q.right)

def upperBoundary3 :
    TmEq (B.over horn32) (Γ.ps .weaken) (middleAt c f g h u v s t r)
      (threeFaces u v (upperFace c f g h u v)) (A.ps .weaken) := by
  let W := D.segal.regular.ctx.wf
  let e := (genericMember (B := B) W (face 3 1)).proof
  let p := D.enter (face 3 1)
  let a := leTrans e.left.left e.left.right
  let k := p.compareParameter (.snd (.fst (.var 0))) (.fst (.fst (.var 0))) a e.right
  let t := (p.tetraBeta a (leRefl (leSides a.form).2)).sym.trans (p.face1 a)
  have r := k.trans t
  rw [← upperFace_ps] at r
  exact D.shell.hornPatch.unique
    (D.tetraBody.restrict W (hornSame.forward.trans (hornInSimplex 3 2))) r D.outerBoundary

def strictTetra : HasType B Γ (tetra c f g h u v)
    (fill A u v (upperFace c f g h u v) (lowerFace c f g h u v)) := by
  let W := D.segal.regular.ctx.wf
  let e := (genericMember (B := B) W (face 3 2)).proof
  let p := D.enter (face 3 2)
  let a := leTrans e.left.left e.left.right
  let k := p.compareParameter (.snd (.fst (.var 0))) (.snd (.var 0)) a e.right.symm
  let t := (p.tetraBeta (leRefl (leSides a.form).1) a).sym.trans (p.face2 a)
  have r := k.trans t
  rw [← lowerFace_ps] at r
  let b := D.tetraBody.restrict W (Shell.rimSame.forward.trans (boundaryInSimplex 3))
  exact D.shell.data.intro D.tetraBody
    ((D.shell.fullPatch.unique b r D.upperBoundary3).restrict W Shell.rimSame.backward)

end Triple

end RSTT.Simplicial.Segal
