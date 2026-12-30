import Foundation.RSTT.Simplicial.Segal.Split.Retract

/-!
# RS 5.21 as a consequence of 5.20 for both horns

Only the 2-horn is assumed inner anodyne in forming the product.
The 3-horn on the left is initially just an inclusion.
-/
namespace RSTT.Simplicial.Segal.Split

variable {decls : List (Arity sig)}
open RSTT RSTT.Ordinary RSTT.Simplicial
open RSTT.Simplicial.PrismRetract (triple)

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ Ψ Ω : TopeCtx sig n}
  {Γ : Ctx sig n m} {A : Ty sig n m} {a b f : Tm sig n m}
  {p q x y z s t u v w : Point sig n}

variable {k : Side} {B : Base (Language.mk theory decls) n} {g h : Tm sig n m}
  {I : Cube sig} {φ ψ : Shape I} {b₀ : Tm sig (n+1) m}

open RSTT.Simplicial.Segal (InnerAnodyne)

theorem small_sub {l : Nat} (σ : TSub sig n m l) :
    (smallFill k A h).sub σ = smallFill k (A.sub σ) (h.sub σ) := by
  rw [smallFill, Ty.sub, ← Ty.mixed, Tm.openSection_sub]
  rfl

theorem big_sub {l : Nat} (σ : TSub sig n m l) :
    (bigFill k A h).sub σ = bigFill k (A.sub σ) (h.sub σ) := by
  rw [bigFill, Ty.sub, ← Ty.mixed, hat_sub]
  rfl

theorem pull_sub {l : Nat} (σ : TSub sig n m l) :
    (pull k f).sub σ = pull k (f.sub σ) := by
  simp only [pull, Tm.sub, Tm.mixed]

def retract (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A)) :
    JudgmentalRetract B Γ (smallFill k A h) (bigFill k A h)
      (.lam (sectionMap k (.var 0))) (.lam (pull k (.var 0))) := by
  let l : IsType B Γ (smallFill k A h) := (smallData c d).form
  let r : IsType B Γ (bigFill k A h) := (bigData c d).form
  have x := l.newest
  have y := r.newest
  have i := d.wk l
  have j := d.wk r
  rw [small_sub] at x
  rw [big_sub] at y
  simp only [Judgment.sub, Ty.diagram_sub] at i j
  refine .ofBodies ?_ ?_ ?_
  · rw [big_sub]
    exact sectionTyped (c.wk l) i x
  · rw [small_sub]
    exact pullTyped (c.wk r) j y
  · rw [pull_sub, small_sub]
    exact equation (c.wk l) i x

def inner (k : Side) (ax : InnerAnodyne.Provides k.rim (simplex 3)) :
    InnerAnodyne k.rim (simplex 3) where
  inclusion := hornInSimplex 3 k.index
  contract := by
    intro entries n m B Γ A a s u
    let c := s.typed.regular.out.openPi.1
    let w := c.regular.ctx
    have d : HasType B Γ (.extLam k.rim a) (.diagram k.rim A) := .shapeLam w u
    let i := InnerAnodyne.pushoutRight (hornInSimplex 3 k.index) InnerAnodyne.horn ax
    let b := i.contract s (bigData c d).boundary
    let r := (retract c d).contract b
    exact r.convertContr (.extEq (hornInSimplex 3 k.index) w
      (.tyRefl (c.rebase (.enter w.wf _))) (Diagram.openBeta w u))

def omit1 (ax : InnerAnodyne.Provides (Simplicial.horn 3 1) (simplex 3)) :
    InnerAnodyne (Simplicial.horn 3 1) (simplex 3) := inner .omit1 ax

def omit2 (ax : InnerAnodyne.Provides (Simplicial.horn 3 2) (simplex 3)) :
    InnerAnodyne (Simplicial.horn 3 2) (simplex 3) := inner .omit2 ax

end RSTT.Simplicial.Segal.Split
