import Foundation.RSTT.Simplicial.Covariant.Naturality

/-!
# Sending a contraction across a fiberwise equivalence

An element of the target total has a preimage over precisely its
first projection. Compare this pair to the center of the source,
apply the map on totals, then use the fiber path at the fixed base.
-/
namespace RSTT.Simplicial.Segal.InitialFiber

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}
  {P Q : Ty sig n (m+1)}

namespace Totals
variable {w : Tm sig n (m+1)}

def image (w : Tm sig n (m+1)) (x u : Tm sig n m) :=
  Tm.pair x ((w.sub (TSub.one x)).app u)

theorem image_sub (w : Tm sig n (m+1)) (x u : Tm sig n m) (σ : TSub sig n m l) :
    (image w x u).sub σ = image (w.sub (TSub.lift σ)) (x.sub σ) (u.sub σ) := by
  rw [image, Tm.sub, Tm.sub, Tm.inst_sub]
  rfl

def imageTyped (q : IsType B (Γ.snoc A) Q) (e : HasType B (Γ.snoc A) w (P.arrow Q))
    (a : HasType B Γ x A) (b : HasType B Γ u (P.sub (TSub.one x))) :
    HasType B Γ (image w x u) (.sigma A Q) := by
  have i := e.replace (.one a.regular.ctx a)
  rw [Judgment.sub, Ty.arrow_sub] at i
  exact .pair a.regular.out q a (i.applyArrow b)

def imagePath (q : IsType B (Γ.snoc A) Q) (e : HasType B (Γ.snoc A) w (P.arrow Q))
    (a : HasType B Γ x A) (b : HasType B Γ u (P.sub (TSub.one x)))
    (d : HasType B Γ y A) (t : HasType B Γ v (P.sub (TSub.one y)))
    (l : Path B Γ (.sigma A P) (.pair x u) (.pair y v)) :
    Path B Γ (.sigma A Q) (image w x u) (image w y v) := by
  let X := l.typed.regular.out.openPath.1
  let Y := Derivation.sigmaF a.regular.out q
  let M := Y.wk X
  let r := (TypedSubst.shift a.regular.out.extend).comp (.shift X.openSigma.2.extend)
  have h := q.replace (r.lift (X.pairFields.regular.ctx.snoc (a.regular.out.replace r))
    (.tyRefl (a.regular.out.replace r)))
  have k := X.pairFields.regular.out
  rw [Ty.sub] at k
  let s := k.openSigma
  have j := X.openSigma.2.newest
  have z : HasType B ((Γ.snoc A).snoc P)
      (.pair (.var 1) (.app (w.sub TSub.shift) (.var 0))) (((Ty.sigma A Q).sub TSub.shift).sub TSub.pack) := by
    rw [Ty.sub_comp]
    change HasType _ _ _ ((Ty.sigma A Q).sub TSub.dropTwo)
    rw [Ty.sub]
    have p := a.regular.out.newest.wk X.openSigma.2
    rw [Judgment.sub, Ty.sub_comp] at p
    refine .pair s.1 h p ?_
    rw [Ty.sub_comp, TSub.lift_one_arg, TSub.snoc_one]
    exact (e.wkArrow X.openSigma.2).applyArrow j
  have L := M.sigmaElimBeta z a b
  have R := M.sigmaElimBeta z d t
  rw [Ty.drop_inst] at L R
  have E := (l.onBody (D := .sigma A Q) (M.splitBody z)).changeEnds L R
  simp only [Tm.sub, Tm.sub_comp] at E
  exact E

def compare (q : IsType B (Γ.snoc A) Q) (e : HasType B (Γ.snoc A) w (P.arrow Q))
    (r : Witness B (Γ.snoc A) (P.isEquiv Q w))
    (c : Contr B Γ (.sigma A P)) (d : HasType B Γ z (.sigma A Q)) :
    Path B Γ (.sigma A Q) (image w c.term.fst.fst c.term.fst.snd) z := by
  let a := Derivation.fst c.center
  let b := Derivation.snd c.center
  let i := Derivation.fst d
  have k := r.inst i
  rw [Ty.isEquiv_sub] at k
  let y := k.preimage (.snd d)
  let path := c.join (.pair a.regular.out c.center.regular.out.openSigma.2 a b)
    (.pair i.regular.out c.center.regular.out.openSigma.2 i y.1.typed)
  exact (imagePath q e a b i y.1.typed path).concat
    ((Total.fixedPair q i y.2).concat (Derivation.sigmaEta d).sym.toPath)

def transfer (q : IsType B (Γ.snoc A) Q) (e : HasType B (Γ.snoc A) w (P.arrow Q))
    (r : Witness B (Γ.snoc A) (P.isEquiv Q w))
    (c : Contr B Γ (.sigma A P)) : Contr B Γ (.sigma A Q) := by
  let Y := Derivation.sigmaF q.regular.ctx.openCtx.2 q
  have i := Y.newest
  rw [Ty.sub] at i
  let j := (TypedSubst.shift Y.extend).lift i.regular.out.openSigma.1.extend (.tyRefl i.regular.out.openSigma.1)
  let X : Contr B (Γ.snoc (.sigma A Q)) (.sigma (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))) :=
    ⟨c.term.sub TSub.shift, by rw [← Ty.sub, ← Ty.isContr_sub]; exact c.typed.wk Y⟩
  have g := e.replace j
  have f := r.subst j
  rw [Judgment.sub, Ty.arrow_sub] at g
  rw [Ty.isEquiv_sub] at f
  apply contract (imageTyped q e (.fst c.center) (.snd c.center))
  rw [Ty.sub, image_sub, Tm.sub, Tm.sub, Tm.sub]
  exact compare i.regular.out.openSigma.2 g f X i

end Totals
end RSTT.Simplicial.Segal.InitialFiber
