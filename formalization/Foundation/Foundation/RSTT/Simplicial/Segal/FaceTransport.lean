import Foundation.RSTT.Simplicial.Segal.StrictTetra

/-!
# Moving one prescribed face by an internal path

Keep the other three fixed. The motive is always the type of fillers
with *strict* prescribed boundary, even for a propositional change.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j : Tm sig n m} {σ : TSub sig n m l}

def TwoCell.sub (q : TwoCell B Γ A x y z f g h u) (s : TypedSubst B Γ Δ σ) :
    TwoCell B Δ (A.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (f.sub σ)
      (g.sub σ) (h.sub σ) (u.sub σ) :=
  ⟨q.base.sub s, q.side.sub s, q.diag.sub s, by rw [← hom₂_sub]; exact q.triangle.replace s⟩

def TwoCell.withTriangle {k : Tm sig n m} (q : TwoCell B Γ A x y z f g h u)
    (t : HasType B Γ k (hom₂ A f g h)) : TwoCell B Γ A x y z f g h k :=
  ⟨q.base, q.side, q.diag, t⟩

namespace Shell

variable (D : Shell B Γ A x y z w f g h a b d u v i j) {k : Tm sig n m}
include D

def sub (p : TypedSubst B Γ Δ σ) :
    Shell B Δ (A.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (w.sub σ) (f.sub σ)
      (g.sub σ) (h.sub σ) (a.sub σ) (b.sub σ) (d.sub σ) (u.sub σ) (v.sub σ)
      (i.sub σ) (j.sub σ) :=
  ⟨D.front.sub p, D.back.sub p, D.upper.sub p, D.lower.sub p⟩

def moveFront (p : Path B Γ (hom₂ A f g a) u k)
    (e : Witness B Γ (fill A u v i j)) :
    Witness B Γ (fill A k v i j) := by
  let h := D.front.triangle.regular.out
  let l := D.sub (TypedSubst.shift h.extend)
  have r := h.newest
  rw [hom₂_sub] at r
  let M := (Shell.mk (l.front.withTriangle r) l.back l.upper l.lower).form
  have t := M.transport (d := e.term) p.typed (by
    simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst]
    exact e.typed)
  simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst] at t
  exact t.witness

def moveBack (p : Path B Γ (hom₂ A g h b) v k)
    (e : Witness B Γ (fill A u v i j)) :
    Witness B Γ (fill A u k i j) := by
  let h := D.back.triangle.regular.out
  let l := D.sub (TypedSubst.shift h.extend)
  have r := h.newest
  rw [hom₂_sub] at r
  let M := (Shell.mk l.front (l.back.withTriangle r) l.upper l.lower).form
  have t := M.transport (d := e.term) p.typed (by
    simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst]
    exact e.typed)
  simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst] at t
  exact t.witness

def moveUpper (p : Path B Γ (hom₂ A a h d) i k)
    (e : Witness B Γ (fill A u v i j)) :
    Witness B Γ (fill A u v k j) := by
  let h := D.upper.triangle.regular.out
  let l := D.sub (TypedSubst.shift h.extend)
  have r := h.newest
  rw [hom₂_sub] at r
  let M := (Shell.mk l.front l.back (l.upper.withTriangle r) l.lower).form
  have t := M.transport (d := e.term) p.typed (by
    simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst]
    exact e.typed)
  simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst] at t
  exact t.witness

def moveLower (p : Path B Γ (hom₂ A f b d) j k)
    (e : Witness B Γ (fill A u v i j)) :
    Witness B Γ (fill A u v i k) := by
  let h := D.lower.triangle.regular.out
  let l := D.sub (TypedSubst.shift h.extend)
  have r := h.newest
  rw [hom₂_sub] at r
  let M := (Shell.mk l.front l.back l.upper (l.lower.withTriangle r)).form
  have t := M.transport (d := e.term) p.typed (by
    simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst]
    exact e.typed)
  simp only [fill_sub, Tm.sub, Tm.drop_inst, Ty.drop_inst] at t
  exact t.witness

end Shell

end RSTT.Simplicial.Segal
