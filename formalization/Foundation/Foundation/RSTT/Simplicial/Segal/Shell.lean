import Foundation.RSTT.Simplicial.Segal.Associativity

/-!
# The four triangles of a tetrahedron

Use the order 2, 1, 3, 0 so the tail represents precisely the horn of
RS 5.16. All gluing is along faces in the same ambient cube.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j : Tm sig n m} {σ : TSub sig n m l}

namespace Patch
variable {I : Cube sig} {U V W : Shape I} {p q r : Tm sig (n+1) m}

private def meetBranch (w : WF B.cube B.faces) (d : Shape.Inclusion theory W U)
    (e : TmEq (B.over (U.inter V)) (Γ.ps .weaken) p q (A.ps .weaken)) :
    TmEq ((B.over W).add (V.atPoint (.var 0))) (Γ.ps .weaken) p q (A.ps .weaken) := by
  let h := (BaseMap.enter (B := B) w W).wf.cons (V.atPoint_form (.var 0))
  let a : Holds ((B.over W).add (V.atPoint (.var 0))) (W.atPoint (.var 0)) :=
    bySlot h (.there .here)
  let b : Holds ((B.over W).add (V.atPoint (.var 0))) (V.atPoint (.var 0)) := bySlot h .here
  refine e.changeFaces h ?_
  intro t k
  cases k with
  | here => exact ⟨h, .conj (includeMember d (.var 0) a).proof b.proof⟩
  | there j => exact bySlot h (.there (.there j))

/-- Pairwise overlap checks suffice when adding one piece to a union. -/
def prepend (t : Patch B Γ A V W q r)
    (b : HasType (B.over U) (Γ.ps .weaken) p (A.ps .weaken))
    (e : TmEq (B.over (U.inter V)) (Γ.ps .weaken) p q (A.ps .weaken))
    (d : TmEq (B.over (U.inter W)) (Γ.ps .weaken) p r (A.ps .weaken)) :
    Patch B Γ A U (V.union W) p (paste V W q r) := by
  let w := t.type.regular.ctx.wf
  let K := U.inter (V.union W)
  let l := Shape.Inclusion.interLeft U (V.union W) (T := theory)
  let a := genericMember (B := B) w K
  exact ⟨t.type, b, t.typed,
    .localEq (p := V.atPoint (.var 0)) (q := W.atPoint (.var 0)) ⟨a.context, a.proof.right⟩
      (b.restrict w l) (t.typed.restrict w (.interRight _ _))
      ((meetBranch (A := A) (Γ := Γ) w l e).trans (overBranch K w t.first.sym))
      ((meetBranch (A := A) (Γ := Γ) w l d).trans (overBranch K w t.second.sym))⟩

end Patch

namespace Shell

abbrev ends3 := (face 3 3).union (face 3 0)
abbrev horn32 := (face 3 1).union ends3
abbrev rim3 := (face 3 2).union horn32

def hornSame : Shape.Same theory horn32 (Simplicial.horn 3 2) := by
  refine ⟨.fromUnion (faceInHorn _ _ 1 (by decide))
    (.fromUnion (faceInHorn _ _ 3 (by decide)) (faceInHorn _ _ 0 (by decide))), fromHorn ?_⟩
  intro k n
  by_cases a : k = 1
  · subst k; exact .unionLeft _ _
  by_cases b : k = 3
  · subst k; exact (Shape.Inclusion.unionLeft _ _).trans (.unionRight _ _)
  have z : k = 0 := (by decide : ∀ t : Fin 4, t ≠ 2 → t ≠ 1 → t ≠ 3 → t = 0) k n a b
  subst k
  exact (Shape.Inclusion.unionRight _ _).trans (.unionRight _ _)

def rimSame : Shape.Same theory rim3 (Simplicial.boundary 3) :=
  let e := restoreFace 3 2
  ⟨Shape.Inclusion.fromUnion (faceInBoundary 3 2) (hornSame.forward.trans (hornInBoundary 3 2)),
   e.backward.trans (.fromUnion (hornSame.backward.trans (.unionRight _ _)) (.unionLeft _ _))⟩

abbrev s : Point sig (n+1) := .fst (.fst (.var 0))
abbrev t : Point sig (n+1) := .snd (.fst (.var 0))
abbrev r : Point sig (n+1) := .snd (.var 0)

def baseFaces (u v : Tm sig n m) : Tm sig (n+1) m :=
  paste (face 3 3) (face 3 0) (.eval (u.ps .weaken) (.pair s t)) (.eval (v.ps .weaken) (.pair t r))

def threeFaces (u v i : Tm sig n m) : Tm sig (n+1) m :=
  paste (face 3 1) ends3 (.eval (i.ps .weaken) (.pair s r)) (baseFaces u v)

def fourFaces (u v i j : Tm sig n m) : Tm sig (n+1) m :=
  paste (face 3 2) horn32 (.eval (j.ps .weaken) (.pair s r)) (threeFaces u v i)

/-- Actual ∂Δ³ endpoint, with the same boundary presentation as the higher horns. -/
def fill (A : Ty sig n m) (u v i j : Tm sig n m) : Ty sig n m :=
  .ext (Simplicial.boundary 3) (simplex 3) (A.ps .weaken) (fourFaces u v i j)

theorem fill_sub (A : Ty sig n m) (u v i j : Tm sig n m) (σ : TSub sig n m l) :
    (fill A u v i j).sub σ =
      fill (A.sub σ) (u.sub σ) (v.sub σ) (i.sub σ) (j.sub σ) := by
  simp only [fill, fourFaces, threeFaces, baseFaces, paste, Ty.sub, Tm.sub, Ty.mixed, Tm.mixed]

end Shell

structure Shell (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (x y z w f g h a b d u v i j : Tm sig n m) where
  front : TwoCell B Γ A x y z f g a u
  back : TwoCell B Γ A y z w g h b v
  upper : TwoCell B Γ A x z w a h d i
  lower : TwoCell B Γ A x y w f b d j

end RSTT.Simplicial.Segal
