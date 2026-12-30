import Foundation.RSTT.Simplicial.Covariant.RepresentablePaths

/-!
# RS 8.13 and 8.19

For the forward direction contract each lift through the degeneracy
section of the lower-triangle projection. For the converse use the strict
retract alone. No function extensionality assumption is needed.
-/
namespace RSTT.Simplicial.Segal.Representable

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}

def pairLine {P : Ty sig n (m+1)} {w : Tm sig n (m+2)}
    (e : Path B Γ (.sigma A P) (.pair a b) (.pair u v)) (T : IsType B Γ D)
    (a₀ : HasType B Γ a A) (b₀ : HasType B Γ b (P.sub (TSub.one a)))
    (u₀ : HasType B Γ u A) (v₀ : HasType B Γ v (P.sub (TSub.one u)))
    (t : HasType B ((Γ.snoc A).snoc P) w (D.sub TSub.dropTwo)) :
    Path B Γ D (w.sub (TSub.two a b)) (w.sub (TSub.two u v)) := by
  let y := T.wk e.typed.regular.out.openPath.1
  have s : HasType B ((Γ.snoc A).snoc P) w ((D.sub TSub.shift).sub TSub.pack) := by
    rw [Ty.sub_comp]
    exact t
  have i := y.sigmaElimBeta s a₀ b₀
  have j := y.sigmaElimBeta s u₀ v₀
  rw [Ty.drop_inst] at i j
  exact (e.onBody (D := D) (y.splitBody s)).changeEnds i j

def sectionLine (U : Edge B Γ A x y f) (V : Edge B Γ A y z g)
    (R : Edge B Γ A x z h) (t : HasType B Γ v (hom₂ A f g h))
    (C : Contr B Γ (composites A x z f g)) :
    Path B Γ (squares A x f g) (includeCell C.term.fst) (join v (secondDegeneracy h)) := by
  let T := homForm U.src V.tgt
  let Y := triangleFamily U V
  let ρ := (TypedSubst.shift T.extend).comp (.shift Y.extend)
  let p := U.sub ρ
  let q := V.sub ρ
  have i := T.newest.wk Y
  simp only [Judgment.sub, Ty.sub_comp, Tm.sub_comp, hom_sub] at i
  let r := Edge.mk p.src q.tgt i
  have j := Y.newest
  change HasType _ _ _ ((hom₂ (A.sub TSub.shift) (f.sub TSub.shift)
      (g.sub TSub.shift) (.var 0)).sub TSub.shift) at j
  rw [hom₂_sub, Ty.sub_comp, Tm.sub_comp, Tm.sub_comp] at j
  let H := Halves.mk (TwoCell.mk p q r j) (TwoCell.mk (idEdge p.src) r r (rightTriangle r))
  let i₀ := composite C
  let j₀ := compWitness C
  have e := C.join (Segal.pair U V ⟨U.src,V.tgt,i₀⟩ j₀) (Segal.pair U V R t)
  have k := pairLine (w := join (.var 0) (secondDegeneracy (.var 1))) e (squaresForm U V)
    i₀ (by rw [triangles_inst]; exact j₀) R.arrow (by rw [triangles_inst]; exact t)
    (by rw [squares_sub]; exact H.typed)
  simp only [join_sub, second_sub] at k
  exact k

def SquareLift.contraction (L : SquareLift B Γ A x y z f g d)
    (S : Witness B Γ (isSegal A)) (C : Contr B Γ (composites A x z f g)) :
    Path B Γ (squares A x f g) (includeCell C.term.fst) d :=
  (sectionLine L.first L.second L.across L.lowerFace C).concat
    ((canonical L.halves.low L.high L.upperFace S).concat L.cancel.sym.toPath)

def contractLifts (S : Witness B Γ (isSegal A))
    (U : Edge B Γ A x y f) (V : Edge B Γ A y z g) : Contr B Γ (squares A x f g) := by
  let C := specialize S U V
  let T := squaresForm U V
  have i : HasType B Γ (includeCell C.term.fst) (squares A x f g) :=
    (asHalves U V C.center).typed
  have j := T.newest
  let c : Contr B (Γ.snoc (squares A x f g))
      (composites (A.sub TSub.shift) (x.sub TSub.shift) (z.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift)) :=
    ⟨C.term.sub TSub.shift, by
      rw [← composites_sub, ← Ty.isContr_sub]
      exact C.typed.wk T⟩
  have s := S.typed.wk T
  rw [Judgment.sub, isSegal_sub] at s
  rw [squares_sub] at j
  let L := SquareLift.mk (U.wk T) (V.wk T) j
  apply contract i
  rw [squares_sub, includeCell_sub]
  exact L.contraction s.witness c

def covariant (S : Witness B Γ (isSegal A)) (X : HasType B Γ x A) :
    Covariant B Γ A (outgoing A x) := by
  apply covariantOfTotal (outForm X)
  intro l Δ σ y z g f e V i
  rw [outgoing_sub, fiberAt, outgoing_inst] at i
  have s := S.typed.replace e
  rw [Judgment.sub, isSegal_sub] at s
  let U := Edge.mk (X.replace e) V.src i
  rw [outgoing_sub, through_outgoing, fiberAt, outgoing_inst]
  exact (startData U V).contract (contractLifts s.witness U V)

def discreteHom (S : Witness B Γ (isSegal A)) (X : HasType B Γ x A) (Y : HasType B Γ y A) :
    Witness B Γ (isDiscrete (hom A x y)) := by
  rw [← outgoing_inst]
  exact (covariant S X).fiberDiscrete Y

end RSTT.Simplicial.Segal.Representable
