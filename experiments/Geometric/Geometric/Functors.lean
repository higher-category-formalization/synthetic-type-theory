import Geometric.Strings
import Geometric.AllHorns
import SimplicialModels.Parameters

/-!
# RS 6.1 for arbitrary maps between ordinary nerves

Postcomposition commutes with chosen strict fillers. For 2-horns the
square comes from the interpreted restriction. Reading the three edges
turns it into preservation of the original composition. The statement is
external, for ordinary categories in independently chosen universes.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families
universe u v w r

theorem inverseSquare {A B D E : Double} {i : Hom A B} {j : Hom D E}
    (s : Inverse i) (t : Inverse j) (a : Hom A D) (b : Hom B E)
    (p : b.comp i = j.comp a) : a.comp s.inv = t.inv.comp b := by
  apply Hom.ext
  intro m n z
  have h : b.app z = j.app (a.app (s.inv.app z)) :=
    (congrArg b.app (Hom.at s.right z).symm).trans (Hom.at p _)
  exact (Hom.at t.left _).symm.trans (congrArg t.inv.app h.symm)

variable {X : Double.{u}} {Y : Double.{v}}

theorem postAll {d : Nat} (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d)
    (s : Inverse (rs55 X)) (t : Inverse (rs55 Y)) (F : Hom X Y) :
    (postAt (geo (simplex d)) F).comp (allHorns j lo hi s).inv =
      (allHorns j lo hi t).inv.comp (postAt (geo (horn d j)) F) :=
  inverseSquare (allHorns j lo hi s) (allHorns j lo hi t) _ _ rfl

theorem postTriangle (s : Inverse (rs55 X)) (t : Inverse (rs55 Y)) (F : Hom X Y) :
    (postAt (geo (simplex 2)) F).comp s.inv =
      t.inv.comp (postAt (geo horn₂₁) F) := by
  have h := Parameters.square F
  rw [interpreted_eq, interpreted_eq] at h
  exact inverseSquare s t _ _ h

namespace Nerves
open Cat
variable {C : Cat.{u,v}} {D : Cat.{w,r}} (F : Hom C.object D.object)
  {m n : Nat} {I : Cube sig} {K : Shape I}

theorem map_edge (a : (C.diagrams (shape K)).level m n) (p : Arrow 1 m) (q : Arrow 0 n)
    (u : Map (shape (simplex 1)) (shape K)) :
    mapMor F (edge a p q u) = edge ((postAt (geo K) F).app a) p q u :=
  readMor F (n := 0) (a.app ((p,q), u.app (Simplex.encode (.id 1)))) 0 1 (by decide)

/-- Every horn, with a specified parameter vertex. -/
theorem map_horn (a : (C.diagrams (shape horn₂₁)).level m n)
    (i : Fin (m+1)) (q : Arrow 0 n) :
    mapMor F (C.seq (edge a (pin i) q bottom) (edge a (pin i) q Transfer.right)) =
      D.seq (mapMor F (edge a (pin i) q bottom)) (mapMor F (edge a (pin i) q Transfer.right)) := by
  have h : (postAt (geo (simplex 2)) F).app (C.rs55Inverse.inv.app a) =
      D.rs55Inverse.inv.app ((postAt (geo horn₂₁) F).app a) :=
    Hom.at (postTriangle C.rs55Inverse D.rs55Inverse F) a
  rw [← inverse_diagonal, map_edge, h, inverse_diagonal, map_edge, map_edge]

/-- RS 6.1, read in the category that was supplied as input. -/
theorem map_seq (f g : C.Mor) (p : C.tgt f = C.src g) :
    mapMor F (C.seq f g) = D.seq (mapMor F f) (mapMor F g) := by
  have h := map_horn F (hornInput C f g p) 0 (.id 0)
  rw [read_bottom f g p,read_right f g p] at h
  exact h

end Nerves
end RSTT.Simplicial.Transfer.Geometric
