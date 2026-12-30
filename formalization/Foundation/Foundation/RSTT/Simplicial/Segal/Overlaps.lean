import Foundation.RSTT.Simplicial.Segal.Shell

/-!
# Agreement on the six common edges
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j : Tm sig n m} {σ : TSub sig n m l}

namespace TwoCell

def diagOn {s t : Point sig n} (q : TwoCell B Γ A x y z f g h u)
    (ht : Typed B.cube t interval) (e : Deriv theory B.cube B.faces (.eq t s)) :
    TmEq B Γ (.eval u (.pair s t)) (.eval h s) A := by
  let w := q.base.src.regular.ctx.wf
  let hs := e.rightTyped ht
  have a := q.triangle.evalPointEq (.pair hs ht) (.pair hs hs)
    (triangleMember (B := B) w (.relCongrRight (S := sig) () e (leRefl ht)))
    (triangleMember (B := B) w (leRefl hs))
    ⟨w, .pairCongr hs ht (.refl hs) e⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at a
  exact a.trans (q.diagonalEq hs)

end TwoCell

namespace Shell
variable (D : Shell B Γ A x y z w f g h a b d u v i j)
include D

def outerPatch : Patch B Γ A (face 3 3) (face 3 0)
    (.eval (u.ps .weaken) (.pair s t)) (.eval (v.ps .weaken) (.pair t r)) := by
  let H := D.front.base.src.regular
  let K := (face 3 3).inter (face 3 0)
  let e := genericMember (B := B) H.ctx.wf K
  let p := genericMember (B := B) H.ctx.wf (face 3 3)
  let q := genericMember (B := B) H.ctx.wf (face 3 0)
  exact ⟨H.out, (D.front.enter _).value p.proof.left.right, (D.back.enter _).value q.proof.left.left,
    ((D.front.enter K).right (.fst (.fst (.var 0))) (.snd (.fst (.var 0))) e.proof.right.right).trans
      ((D.back.enter K).bottom (.snd (.fst (.var 0))) (.snd (.var 0)) e.proof.left.right.symm).sym⟩

def hornPatch : Patch B Γ A (face 3 1) ends3
    (.eval (i.ps .weaken) (.pair s r)) (baseFaces u v) := by
  let W := D.front.base.src.regular.ctx.wf
  let e := genericMember (B := B) W (face 3 1)
  refine D.outerPatch.prepend ((D.upper.enter _).value (leTrans e.proof.left.left e.proof.left.right)) ?_ ?_
  · let K := (face 3 1).inter (face 3 3)
    let p := (genericMember (B := B) W K).proof
    exact ((D.upper.enter K).bottom (.fst (.fst (.var 0))) (.snd (.var 0)) p.right.right.symm).trans
      ((D.front.enter K).diagOn (.snd (.fst (.var 0))) p.left.right).sym
  · let K := (face 3 1).inter (face 3 0)
    let p := (genericMember (B := B) W K).proof
    exact ((D.upper.enter K).right (.fst (.fst (.var 0))) (.snd (.var 0)) p.right.right).trans
      ((D.back.enter K).right (.snd (.fst (.var 0))) (.snd (.var 0))
        (.trans p.left.right p.right.right)).sym

def fullPatch : Patch B Γ A (face 3 2) horn32
    (.eval (j.ps .weaken) (.pair s r)) (threeFaces u v i) := by
  let W := D.front.base.src.regular.ctx.wf
  let e := genericMember (B := B) W (face 3 2)
  let l := (D.lower.enter (face 3 2)).value (leTrans e.proof.left.left e.proof.left.right)
  refine D.hornPatch.prepend l ?_ (D.outerPatch.prepend l ?_ ?_).overlap
  · let K := (face 3 2).inter (face 3 1)
    let p := (genericMember (B := B) W K).proof
    let k := p.left.right.trans p.right.right
    exact ((D.lower.enter K).diagOn (.snd (.var 0)) k).trans
      ((D.upper.enter K).diagOn (.snd (.var 0)) k).sym
  · let K := (face 3 2).inter (face 3 3)
    let p := (genericMember (B := B) W K).proof
    exact ((D.lower.enter K).bottom (.fst (.fst (.var 0))) (.snd (.var 0)) p.right.right.symm).trans
      ((D.front.enter K).bottom (.fst (.fst (.var 0))) (.snd (.fst (.var 0)))
        (.trans p.left.right.symm p.right.right.symm)).sym
  · let K := (face 3 2).inter (face 3 0)
    let p := (genericMember (B := B) W K).proof
    let q := D.back.enter K
    let z := q.diagOn (.snd (.var 0)) p.left.right
    let a := q.diag.compare (.snd (.fst (.var 0))) (.snd (.var 0))
      ⟨q.base.src.regular.ctx.wf,p.left.right.symm⟩
    exact ((D.lower.enter K).right (.fst (.fst (.var 0))) (.snd (.var 0)) p.right.right).trans
      (z.trans a).sym

def data : ExtensionData B Γ (Simplicial.boundary 3) (simplex 3) (A.ps .weaken)
    (fourFaces u v i j) :=
  let w := D.front.base.src.regular
  ⟨boundaryInSimplex 3, w.ctx, w.out.rebase (.enter w.ctx.wf _),
    D.fullPatch.typed.restrict w.ctx.wf rimSame.backward⟩

def form : IsType B Γ (fill A u v i j) := D.data.form

end Shell

end RSTT.Simplicial.Segal
