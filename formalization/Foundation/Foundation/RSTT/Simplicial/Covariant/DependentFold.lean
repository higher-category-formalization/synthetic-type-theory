import Foundation.RSTT.Simplicial.Covariant.Covariance

/-!
# The folding map for a dependent triangle (RS 8.8)

On the square, fold the base triangle and its dependent section using
the same two guards. The branch comparisons live in the fiber over the
pasted base. The local use of pointOn is inherited from evalPointEq.
-/
namespace RSTT.Simplicial.Segal.DependentTriangle

variable {decls : List (Arity sig)}
open Ordinary TriangleRetract

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {x y u v f g : Tm sig n m}
  {a b q : Tm sig (n+1) m} {σ : TSub sig n m l}
  {s t : Point sig n}

abbrev Input (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (P : Ty sig n (m+1))
    (g f : Tm sig n m) (b : Tm sig (n+1) m) :=
  HasType B Γ f (.ext horn₂₁ triangle (through P g.openSection) b)

theorem evalFiber (P : Ty sig n (m+1)) (g : Tm sig n m) (s : Point sig n) :
    (through P g.openSection).ps (.single s) = fiberAt P (.eval g s) := by
  simp only [through, fiberAt, Ty.mixed, TSub.ps_one, Tm.openSection, Tm.ps, Tm.ps_comp,
    Ty.ps_comp, PSub.weaken_single, Ty.ps_id, Tm.ps_id]
  rfl

def eval (d : Input B Γ P g f b) (h : Typed B.cube s (power 2))
    (u : Holds B (triangle.atPoint s)) : HasType B Γ (.eval f s) (fiberAt P (.eval g s)) := by
  have a := d.openSection.atMember h u
  rw [Judgment.ps,evalFiber] at a
  simp only [Tm.openSection, Tm.ps, Tm.ps_comp, PSub.weaken_single, Tm.ps_id] at a
  exact a

def compare (d : Input B Γ P g f b) (h : Typed B.cube s (power 2))
    (k : Typed B.cube t (power 2)) (u : Holds B (triangle.atPoint s))
    (v : Holds B (triangle.atPoint t)) (e : Holds B (.eq s t)) :
    TmEq B Γ (.eval f s) (.eval f t) (fiberAt P (.eval g s)) := by
  have a := d.evalPointEq h k u v e
  rw [evalFiber] at a
  exact a

def folded (p : IsType B (Γ.snoc A) P) (h : HasType B Γ g (.diagram triangle A))
    (d : Input B Γ P g f b) (k : Typed B.cube s (power 2)) :
    Branches B Γ (le s.fst s.snd) (le s.snd s.fst) (.eval f (TriangleRetract.diag s)) (.eval f s)
      (fiberAt P (TriangleRetract.paste g s)) := by
  let w := h.regular.ctx
  let L := leForm k.fst k.snd
  let R := leForm k.snd k.fst
  let M := Form.conj L R
  let z := TriangleRetract.branches h k
  let r := p.regular.ctx
  let u := Typed.pair k.fst k.fst
  refine ⟨z.cover, p.instantiate w z.paste, ?_, ?_, ?_⟩
  · let e := (TriangleRetract.branches (h.addHyp w L) k).betaL (bySlot (w.wf.cons L) .here)
    exact .conv (eval (d.addHyp w L) u (TriangleRetract.diagMember (B := B.add _) (w.wf.cons L) k))
      (.tySym ((p.addHyp r L).fiberEq e))
  · let m : Holds (B.add (le s.snd s.fst)) (triangle.atPoint s) :=
      bySlot (w.wf.cons R) .here
    let e := (TriangleRetract.branches (h.addHyp w R) k).betaR m
    exact .conv (eval (d.addHyp w R) k m) (.tySym ((p.addHyp r R).fiberEq e))
  · let U := B.add (.conj (le s.fst s.snd) (le s.snd s.fst))
    let m : Holds U (.conj (le s.fst s.snd) (le s.snd s.fst)) :=
      bySlot (w.wf.cons M) .here
    let e := (TriangleRetract.branches (h.addHyp w M) k).betaL ⟨m.context,m.proof.left⟩
    exact .eqConv (compare (d.addHyp w M) u k (TriangleRetract.diagMember (B := U) m.context k)
      ⟨m.context,m.proof.right⟩ (TriangleRetract.diagEq k m)) (.tySym ((p.addHyp r M).fiberEq e))

def enter {I : Cube sig} (d : Input B Γ P g f b) (K : Shape I) :
    Input (B.over K) (Γ.ps .weaken) (P.ps .weaken) (g.ps .weaken) (f.ps .weaken)
      (b.ps (PSub.lift .weaken)) := by
  have r := d.rebase (.enter d.regular.ctx.wf K)
  simp only [Input, HasType, Judgment.ps, Ty.ps, through_ps, Tm.openSection, Tm.ps, Tm.ps_comp, PSub.weaken_lift] at r ⊢
  exact r

end RSTT.Simplicial.Segal.DependentTriangle
