import Simplicial.Comparison
import Foundation.RSTT.Simplicial.Edges

/-!
# A comparison for the operation of composition

The two sides and diagonal of the Foundation triangle select exactly the
three cofaces of the standard simplex. In the ordinary nerve test the
diagonal of the inverse to restriction computes the original composition.
-/
namespace RSTT.Simplicial.Transfer
open RSTT.Interpretation

variable {m n : Nat} {I J : Cube sig} {K : Shape I} {L : Shape J}

def pointMap {t : Point sig 1} (u : Typed (CubeCtx.single I) t J)
    (h : Shape.Inclusion theory K (L.preimage u)) : Map (shape K) (shape L) where
  app {n} x := ⟨(chain n).eval (fun _ => x.val) t,
    (Assigns.atPoint (M := chain n) (ρ := fun _ => x.val) (fun _ => x.property.1) u L).mp
      ((chain_models n).inclusion h x.property).2⟩
  nat f x := Subtype.ext (shift_eval f (fun _ => x.val) t).symm

def coface (a : Arrow 1 2) : Map (standard 1) (standard 2) :=
  ⟨fun z => a.comp z, fun _ _ => rfl⟩

/-- The simplicial Yoneda calculation suffices to check all degrees. -/
theorem agree {X : Space} (f g : Map (standard m) X)
    (e : f.app (Arrow.id m) = g.app (Arrow.id m)) : f = g :=
  Map.ext fun z => (f.nat z (.id m)).trans
    ((congrArg (X.pull z) e).trans (g.nat z (.id m)).symm)

def bottom : Map (shape (simplex 1)) (shape horn₂₁) :=
  pointMap Edges.typedBottom Edges.bottomInHorn
def right : Map (shape (simplex 1)) (shape horn₂₁) :=
  pointMap Edges.typedRight Edges.rightInHorn
def diag : Map (shape (simplex 1)) (shape (simplex 2)) :=
  pointMap RSTT.Simplicial.Square.typedDiagonal
    (Edges.diagonalFace.trans ((faceInSimplex 2 1).preimage _))

abbrev e01 := Arrow.two (show (0 : Fin 3) ≤ 1 by decide)
abbrev e12 := Arrow.two (show (1 : Fin 3) ≤ 2 by decide)
abbrev e02 := Arrow.two (show (0 : Fin 3) ≤ 2 by decide)
abbrev incl := inclusion horn₂₁InSimplex

theorem bottom_eq :
    (incl.comp bottom).comp (Simplex.iso 1).toMap = (Simplex.iso 2).toMap.comp (coface e01) :=
  agree _ _ (Subtype.ext rfl)

theorem right_eq :
    (incl.comp Transfer.right).comp (Simplex.iso 1).toMap = (Simplex.iso 2).toMap.comp (coface e12) :=
  agree _ _ (Subtype.ext rfl)

theorem diag_eq :
    diag.comp (Simplex.iso 1).toMap = (Simplex.iso 2).toMap.comp (coface e02) :=
  agree _ _ (Subtype.ext rfl)

namespace Cat
open Double
universe u v
variable {C : Cat.{u,v}}

abbrev diagrams (C : Cat.{u,v}) (K : Space.{0}) := Double.power (horiz K) C.object

/-- Evaluate at the universal directed arrow over a fixed parameter. -/
def edge (a : (C.diagrams (shape K)).level m n) (p : Arrow 1 m) (q : Arrow 0 n)
    (u : Map (shape (simplex 1)) (shape K)) : C.Mor :=
  (a.app ((p,q), u.app (Simplex.encode (.id 1)))).mor 0 1 (by decide)

/-- A single parameter vertex is enough to observe the composite. -/
abbrev pin (i : Fin (m+1)) : Arrow 1 m := ⟨fun _ => i, fun _ => Fin.le_refl _⟩

def triangleAt (a : (C.diagrams (shape (simplex 2))).level m n)
    (i : Fin (m+1)) (q : Arrow 0 n) : C.String 2 :=
  a.app ((⟨fun _ => i, fun _ => Fin.le_refl _⟩, q), Simplex.encode (.id 2))

theorem edge_eq (a : (C.diagrams (shape (simplex 2))).level m n)
    (i : Fin (m+1)) (q : Arrow 0 n) (u : Map (shape (simplex 1)) (shape (simplex 2)))
    {s t : Fin 3} (p : s ≤ t)
    (eq : u.comp (Simplex.iso 1).toMap = (Simplex.iso 2).toMap.comp (coface (.two p))) :
    edge a (pin i) q u = (triangleAt a i q).mor s t p := by
  have b : u.app (Simplex.encode (.id 1)) = Simplex.encode (.two p) :=
    congrArg (fun j : Map (standard 1) (shape (simplex 2)) => j.app (Arrow.id 1)) eq
  have h := a.nat (Arrow.two p) (Arrow.id 0)
    ((⟨fun _ => i, fun _ => Fin.le_refl _⟩,q), Simplex.encode (.id 2))
  unfold edge
  rw [b]
  have e := congrArg (fun r => a.app ((pin i,q),r))
    (Simplex.encode_nat (.id 2) (.two p))
  exact congrArg (fun y : C.String 1 => y.mor 0 1 (by decide)) (e.trans h)

theorem composite (a : (C.diagrams (shape (simplex 2))).level m n)
    (i : Fin (m+1)) (q : Arrow 0 n) :
    edge a (pin i) q diag =
      C.seq (edge a (pin i) q (incl.comp bottom)) (edge a (pin i) q (incl.comp Transfer.right)) := by
  rw [edge_eq a i q _ (show (0 : Fin 3) ≤ 2 by decide) diag_eq,
    edge_eq a i q _ (show (0 : Fin 3) ≤ 1 by decide) bottom_eq,
    edge_eq a i q _ (show (1 : Fin 3) ≤ 2 by decide) right_eq]
  exact ((triangleAt a i q).seq 0 1 2 _ _).symm

/-- The chosen filler recovers composition on the supplied sides. -/
theorem inverse_diagonal (a : (C.diagrams (shape horn₂₁)).level m n)
    (i : Fin (m+1)) (q : Arrow 0 n) :
    edge (C.rs55Inverse.inv.app a) (pin i) q diag =
      C.seq (edge a (pin i) q bottom) (edge a (pin i) q Transfer.right) := by
  let f := C.rs55Inverse.inv.app a
  have h : (rs55 C.object).app f = a := Hom.at C.rs55Inverse.right a
  have g := congrArg (fun b : (C.diagrams (shape horn₂₁)).level m n =>
    C.seq (edge b (pin i) q bottom) (edge b (pin i) q Transfer.right)) h
  exact (composite f i q).trans g

end Cat
end RSTT.Simplicial.Transfer
