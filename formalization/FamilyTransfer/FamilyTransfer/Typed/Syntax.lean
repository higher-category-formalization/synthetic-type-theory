import FamilyTransfer.Typed.Guards
import Foundation.RSTT.Simplicial.TriangleRetract
import Foundation.RSTT.Simplicial.Segal.Characterization

/-!
# A typed fragment of the actual Foundation syntax

A certificate selects type annotations for ordinary abstractions and
applications. The term index is the original raw de Bruijn syntax.
There is no constructor for a restriction or a triangle retraction.
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double

variable {n m k : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}

inductive Kind where
  | atom
  | arr (a b : Kind)
  | diag {I : Cube sig} (D : Shape I) (a : Kind)

namespace Kind

def ty (A : Ty sig n m) : Kind → Ty sig n m
  | .atom => A
  | .arr a b => .arrow (ty A a) (ty A b)
  | .diag D a => .diagram D (ty A a)

theorem sub (a : Kind) (A : Ty sig n m) (σ : TSub sig n m k) :
    (a.ty A).sub σ = a.ty (A.sub σ) := by
  induction a <;> simp only [ty, Ty.arrow_sub, Ty.diagram_sub, *]

theorem ps (a : Kind) (A : Ty sig n m) (ρ : PSub sig n k) :
    (a.ty A).ps ρ = a.ty (A.ps ρ) := by
  induction a <;> simp only [ty, Ty.diagram, Ty.shapePi, Ty.arrow, Ty.ps, Tm.ps, Ty.mixed,
    Ty.ps_comp, PSub.weaken_lift, *]
  · rfl
  · rw [← Ty.ps_comp]
    simp only [*]

def form (h : IsType B Γ A) : (a : Kind) → IsType B Γ (a.ty A)
  | .atom => h
  | .arr a b => (form h a).arr (form h b)
  | .diag D a => Diagram.form D (form h a)

end Kind

abbrev Profile (m : Nat) := Fin m → Kind

def more (G : Profile m) (a : Kind) : Profile (m+1) := Fin.cases a G

inductive Code : {n m : Nat} → Base theory.bare n → Profile m → Tm sig n m → Kind → Type
  | var {n m : Nat} {B : Base theory.bare n} {G : Profile m} (j : Fin m) : Code B G (.var j) (G j)
  | lam {n m : Nat} {B : Base theory.bare n} {G : Profile m} {t : Tm sig n (m+1)} {a b}
      (x : Code B (more G a) t b) : Code B G (.lam t) (.arr a b)
  | app {n m : Nat} {B : Base theory.bare n} {G : Profile m} {t r : Tm sig n m} {a b}
      (f : Code B G t (.arr a b)) (x : Code B G r a) : Code B G (.app t r) b
  | abs {n m : Nat} {B : Base theory.bare n} {G : Profile m} {t : Tm sig (n+1) m}
      {I : Cube sig} {D : Shape I} {a} (x : Code (B.over D) G t a) :
      Code B G (.extLam D t) (.diag D a)
  | eval {n m : Nat} {B : Base theory.bare n} {G : Profile m} {f : Tm sig n m}
      {I : Cube sig} {D : Shape I} {a s} (x : Code B G f (.diag D a))
      (hs : Typed B.cube s I) (u : Holds B (D.atPoint s)) :
      Code B G (.eval f s) a
  | paste {n m : Nat} {B : Base theory.bare n} {G : Profile m} {f : Tm sig n m}
      {I : Cube sig} {D : Shape I} {a p q s t} (x : Code B G f (.diag D a))
      (u : Guards B D p q s t) : Code B G (.glue p q (.eval f s) (.eval f t)) a

abbrev Realizes (B : Base theory.bare n) (Γ : Ctx sig n m) (A : Ty sig n m) (G : Profile m) :=
  ∀ i, HasType B Γ (.var i) ((G i).ty A)

variable {G : Profile m} {t : Tm sig n m} {a : Kind}

def Realizes.extend (v : Realizes B Γ A G) (a : Kind) (h : IsType B Γ A) :
    Realizes B (Γ.snoc (a.ty A)) (A.sub TSub.shift) (more G a) := by
  intro i
  rw [← Kind.sub]
  cases i using Fin.cases with
  | zero => exact (a.form h).newest
  | succ j => exact (v j).wk (a.form h)

def Realizes.enter {I : Cube sig} (v : Realizes B Γ A G) (D : Shape I)
    (w : WF B.cube B.faces) :
    Realizes (B.over D) (Γ.ps .weaken) (A.ps .weaken) G := by
  intro i
  rw [← Kind.ps]
  exact (v i).rebase (.enter w D)

noncomputable def Code.typed (d : Code B G t a) (h : IsType B Γ A) (v : Realizes B Γ A G) :
    HasType B Γ t (a.ty A) := by
  induction d with
  | var i => exact v i
  | @lam _ _ _ _ _ a b _ ih =>
    exact .lam (a.form h) (by
      rw [Kind.sub]
      exact ih (h.wk (a.form h)) (v.extend a h))
  | app _ _ f x => exact (f h v).applyArrow (x h v)
  | abs _ ih =>
    apply Derivation.shapeLam h.regular.ctx
    rw [Kind.ps]
    exact ih (h.rebase (.enter h.regular.ctx.wf _)) (v.enter _ h.regular.ctx.wf)
  | eval _ hs u ih => exact Diagram.eval (ih h v) hs u
  | paste _ u ih => exact u.typed (Kind.form h _) (ih h v)

end RSTT.Simplicial.Families
