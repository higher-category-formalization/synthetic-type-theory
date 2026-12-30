import Foundation.RSTT.Simplicial.Covariant.DependentBoundary
import Foundation.RSTT.Simplicial.Segal.FaceTransport

/-! The two components of RS (8.12), with their substitution laws. -/
namespace RSTT.Simplicial.Segal.DependentTriangle

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {x y u v f g : Tm sig n m}
  {a b q : Tm sig (n+1) m} {σ : TSub sig n m l}
  {s t : Point sig n}

variable {w z h k i j d : Tm sig n m} {I J : Cube sig} {U : Shape I} {V : Shape J}
  {p : Point sig (n+1)}

def cellTy (P : Ty sig n (m+1)) (k i j d : Tm sig n m) : Ty sig n m :=
  .ext rim triangle (through P k.openSection) (frame i j d)

def cells (P : Ty sig n (m+1)) (k i j : Tm sig n m) : Ty sig n (m+1) :=
  cellTy (P.sub (TSub.lift TSub.shift)) (k.sub TSub.shift) (i.sub TSub.shift) (j.sub TSub.shift) (.var 0)

/-- RS (8.12) over the specified base triangle k. -/
def pairs (P : Ty sig n (m+1)) (h k u w i j : Tm sig n m) :=
  Ty.sigma (overHom (through P h.openSection) u w) (cells P k i j)

def sections (P : Ty sig n (m+1)) (k i j : Tm sig n m) :=
  Ty.ext horn₂₁ triangle (through P k.openSection) (elbow i j)

theorem cellTy_sub (P : Ty sig n (m+1)) (k i j d : Tm sig n m) (σ : TSub sig n m l) :
    (cellTy P k i j d).sub σ =
      cellTy (P.sub (TSub.lift σ)) (k.sub σ) (i.sub σ) (j.sub σ) (d.sub σ) := by
  simp only [cellTy,Ty.sub,through_sub,Tm.openSection_sub,frame,paste,Tm.sub,elbow_sub,Tm.mixed]

theorem cells_sub (P : Ty sig n (m+1)) (k i j : Tm sig n m) (σ : TSub sig n m l) :
    (cells P k i j).sub (TSub.lift σ) =
      cells (P.sub (TSub.lift σ)) (k.sub σ) (i.sub σ) (j.sub σ) := by
  rw [cells, cellTy_sub, genericFamily, Tm.shift_sub, Tm.shift_sub, Tm.shift_sub]
  rfl

theorem cells_inst (P : Ty sig n (m+1)) (k i j d : Tm sig n m) :
    (cells P k i j).sub (TSub.one d) = cellTy P k i j d := by
  rw [cells, cellTy_sub, genericInst, Tm.drop_inst, Tm.drop_inst, Tm.drop_inst]
  rfl

theorem pairs_sub (P : Ty sig n (m+1)) (h k u w i j : Tm sig n m) (σ : TSub sig n m l) :
    (pairs P h k u w i j).sub σ = pairs (P.sub (TSub.lift σ)) (h.sub σ)
      (k.sub σ) (u.sub σ) (w.sub σ) (i.sub σ) (j.sub σ) := by
  rw [pairs,Ty.sub,overHom_sub,through_sub,Tm.openSection_sub,cells_sub]
  rfl

theorem sections_sub (P : Ty sig n (m+1)) (k i j : Tm sig n m) (σ : TSub sig n m l) :
    (sections P k i j).sub σ = sections (P.sub (TSub.lift σ)) (k.sub σ) (i.sub σ) (j.sub σ) := by
  rw [sections,Ty.sub,through_sub,Tm.openSection_sub,elbow_sub]
  rfl

def secondCell (p : HasType B Γ d (pairs P h k u w i j)) :
    HasType B Γ d.snd (cellTy P k i j d.fst) := by
  rw [← cells_inst]
  exact .snd p

namespace Span

variable (S : Span B Γ A P x y z f g h k u v w i j)
include S

def wk (t : IsType B Γ D) :
    Span B (Γ.snoc D) (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))
      (x.sub TSub.shift) (y.sub TSub.shift) (z.sub TSub.shift) (f.sub TSub.shift)
      (g.sub TSub.shift) (h.sub TSub.shift) (k.sub TSub.shift) (u.sub TSub.shift)
      (v.sub TSub.shift) (w.sub TSub.shift) (i.sub TSub.shift) (j.sub TSub.shift) := by
  refine ⟨familyWk S.family t, S.cell.sub (.shift t.extend), ?_, ?_, ?_, ?_, ?_⟩
  · rw [fiberAt, ← Ty.inst_sub]; exact S.src.wk t
  · rw [fiberAt, ← Ty.inst_sub]; exact S.mid.wk t
  · rw [fiberAt, ← Ty.inst_sub]; exact S.tgt.wk t
  · have e := S.first.wk t
    rw [Judgment.sub,overHom_sub,through_sub,Tm.openSection_sub] at e
    exact e
  · have e := S.second.wk t
    rw [Judgment.sub,overHom_sub,through_sub,Tm.openSection_sub] at e
    exact e

def arrows : IsType B Γ (overHom (through P h.openSection) u w) :=
  ((edgeAlong S.family S.cell.diag S.src).both S.tgt).form

def familyOfCells : IsType B (Γ.snoc (overHom (through P h.openSection) u w)) (cells P k i j) := by
  have d := S.arrows.newest
  rw [overHom_sub,through_sub,Tm.openSection_sub] at d
  exact ((S.wk S.arrows).rimData d).form

def form : IsType B Γ (pairs P h k u w i j) := .sigmaF S.arrows S.familyOfCells

def data : ExtensionData B Γ horn₂₁ triangle (through P k.openSection) (elbow i j) :=
  let r := S.src.regular.ctx
  ⟨horn₂₁InSimplex,r,(S.family.rebase (.enter r.wf triangle)).instantiate
    S.cell.triangle.openSection.regular.ctx S.cell.triangle.openSection,S.hornBody⟩

end Span
end RSTT.Simplicial.Segal.DependentTriangle
