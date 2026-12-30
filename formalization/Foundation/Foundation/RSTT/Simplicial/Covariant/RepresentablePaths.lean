import Foundation.RSTT.Simplicial.Covariant.RepresentableRetract

/-!
# Contracting the upper triangle

For a fixed lower cell with diagonal k, map the contraction of the based
path space Σ(h : hom(x,z)), h = k directly into the type of lifts.
The map sends (h,p) to the lower cell pasted to (5.11)(p).
This avoids reassociating a nested Σ in the object syntax.
-/
namespace RSTT.Simplicial.Segal.Representable

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}

/-- Map a path of pairs into a fixed type, with the branch given on two
separate variables. The computation at the endpoints uses Σ-β. -/
def onBased {p : Tm sig n m} {w : Tm sig n (m+2)}
    (e : HasType B Γ p (.path A a b)) (T : IsType B Γ D)
    (t : HasType B ((Γ.snoc A).snoc (A.toPoint b)) w (D.sub TSub.dropTwo)) :
    Path B Γ D (w.sub (TSub.two b (.refl b))) (w.sub (TSub.two a p)) := by
  let u := e.regular.out.openPath.2.1
  let v := e.regular.out.openPath.2.2
  let Z := Derivation.sigmaF u.regular.out v.toPoint
  let y := T.wk Z
  have s : HasType B ((Γ.snoc A).snoc (A.toPoint b)) w ((D.sub TSub.shift).sub TSub.pack) := by
    rw [Ty.sub_comp]
    exact t
  have f : Path B Γ (.sigma A (A.toPoint b)) (.pair b (.refl b)) (.pair a p) :=
    PathEnd.right.linePath e
  have i := y.sigmaElimBeta s v (b := .refl b) (by rw [Ty.toPoint_inst]; exact .introId v)
  have j := y.sigmaElimBeta s u (b := p) (by rw [Ty.toPoint_inst]; exact e)
  rw [Ty.drop_inst] at i j
  exact (f.onBody (D := D) (y.splitBody s)).changeEnds i j

def fromPath (A : Ty sig n m) (x z h k p : Tm sig n m) :=
  Tm.app (triangleMap A x z (identity x) h h (secondDegeneracy h) k) p

theorem fromPath_sub (A : Ty sig n m) (x z h k p : Tm sig n m) (σ : TSub sig n m l) :
    (fromPath A x z h k p).sub σ =
      fromPath (A.sub σ) (x.sub σ) (z.sub σ) (h.sub σ) (k.sub σ) (p.sub σ) := by
  simp only [fromPath, triangleMap, Tm.sub, Tm.pathMap_sub, hom_sub, triangles_sub,
    identity_sub, second_sub]

section
variable (L : TwoCell B Γ A x y z f g k u)
include L

def mapUpper (R : Edge B Γ A x z h)
    (e : Path B Γ (hom₂ A (identity x) h k) v r) :
    Path B Γ (squares A x f g) (join u v) (join u r) := by
  let a : IsType B Γ (hom₂ A (identity x) h k) := (triangleData (idEdge R.src) R L.diag).form
  let t := L.sub (.shift a.extend)
  have i := a.newest
  rw [hom₂_sub, identity_sub] at i
  let H := Halves.mk t (TwoCell.mk (idEdge t.base.src) (R.wk a) t.diag i)
  have q := e.onBody (D := squares A x f g) (d := join (u.sub TSub.shift) (.var 0))
    (by rw [squares_sub]; exact H.typed)
  simp only [join_sub, Tm.drop_inst] at q
  exact q

def inducedPath (R : Edge B Γ A x z h) {p : Tm sig n m}
    (e : HasType B Γ p (.path (hom A x z) h k)) :
    Path B Γ (squares A x f g) (join u (fromPath A x z k k (.refl k)))
      (join u (fromPath A x z h k p)) := by
  let t := R.arrow.regular.out
  let p₀ := L.diag.arrow.toPoint
  let ρ := (TypedSubst.shift t.extend).comp (.shift p₀.extend)
  let r := L.sub ρ
  have a := t.newest.wk p₀
  simp only [Judgment.sub, Ty.sub_comp, Tm.sub_comp, hom_sub] at a
  let W := Edge.mk r.base.src r.side.tgt a
  have e₀ := p₀.newest
  change HasType _ _ (.var 0) ((Ty.path ((hom A x z).sub TSub.shift) (.var 0)
    (k.sub TSub.shift)).sub TSub.shift) at e₀
  rw [Ty.sub, Ty.sub_comp, Tm.sub_comp, hom_sub] at e₀
  let m₀ := triangleMapTyped (idEdge W.src) W W (rightTriangle W) r.diag
  let H := Halves.mk r (TwoCell.mk (idEdge W.src) W r.diag (m₀.applyArrow e₀))
  have d := onBased e (squaresForm L.base L.side) (w := join (u.sub TSub.dropTwo)
      (fromPath (A.sub TSub.dropTwo) (x.sub TSub.dropTwo) (z.sub TSub.dropTwo)
        (.var 1) (k.sub TSub.dropTwo) (.var 0)))
    (by rw [squares_sub]; exact H.typed)
  simp only [join_sub, fromPath_sub, Tm.drop_two, Ty.drop_two] at d
  exact d

def canonical (R : Edge B Γ A x z h)
    (v₀ : HasType B Γ v (hom₂ A (identity x) h k)) (S : Witness B Γ (isSegal A)) :
    Path B Γ (squares A x f g) (join u (secondDegeneracy k)) (join u v) := by
  let r := (theorem510 S R L.diag).preimage v₀
  let q := triangleMapBeta (idEdge L.base.src) L.diag L.diag (rightTriangle L.diag)
  exact (mapUpper L L.diag q.sym.toPath).concat
    ((inducedPath L R r.1.typed).concat (mapUpper L R r.2))

end
end RSTT.Simplicial.Segal.Representable
