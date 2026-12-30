import Geometric.Filling
import Geometric.Product
import SimplicialModels.Transfer

/-!
# Ordinary Lean transfer to every horn, in the strictly unique case

A strict inverse to the interpreted 5.5 term yields a chosen inverse on
the powers of each actual horn inclusion. This applies to the vertically
discrete nerve of any ordinary category. In dimension three, the chosen
inverse is exhibited as extension on the union and evaluation on the
copy of Δ³, with a strict boundary.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Weighted Double Families Segal

universe u v w
variable {X : Double.{u}} {W : Double.{w}} {d : Nat}

/-- RS 5.20 with strict unique filling, transported using the square
of the pushout product in the actual shape presentation. -/
def uniqueProduct (j : Fin (d+1)) (s : Inverse (rs55 X)) :
    Inverse (restrict (horizontal (largeMap j)) X) :=
  (restrictionSquare (liftSquare (productSquare j)) X).symm.transfer
    (Product.inverse (hornPart j) inner
      ((restrictionSquare (liftSquare hornSquare) X).transfer s))

def allHorns (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d)
    (s : Inverse (rs55 X)) : Inverse (restrict (horizontal (smallMap j)) X) :=
  (actual j lo hi).inverse X (uniqueProduct j s)

noncomputable def fromInterpreted (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d)
    (s : Inverse (interpreted X)) :
    Inverse (restrict (embed (hornInSimplex d j)) X) :=
  allHorns j lo hi (by rw [← interpreted_eq]; exact s)

def onNerve (C : Cat.{u,v}) (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d) :
    Inverse (restrict (embed (hornInSimplex d j)) C.object) :=
  allHorns j lo hi C.rs55Inverse

namespace Strict

variable {I : Cube sig} {K L : Shape I} {i : Shape.Inclusion theory K L}
  {h : Hom W (Double.power (geo K) X)}

def choose (r : Inverse (restrict (embed i) X)) (h : Hom W (Double.power (geo K) X)) :
    Diagrams.Fill (embed i) h :=
  Diagrams.asFill ⟨r.inv.comp h, Hom.ext fun z => Hom.at r.right (h.app z)⟩

theorem uniqueFill (r : Inverse (restrict (embed i) X)) (t : Diagrams.Fill (embed i) h) :
    choose r h = t :=
  Sec.ext (Hom.ext fun z => (congrArg r.inv.app (Hom.at (Diagrams.asLift t).lies z).symm).trans
    (Hom.at r.left _))

end Strict

def nerveFill (C : Cat.{u,v}) (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d)
    (h : Hom W (Double.power (geo (horn d j)) C.object)) :
    Diagrams.Fill (embed (hornInSimplex d j)) h :=
  Strict.choose (onNerve C j lo hi) h

theorem nerveUnique (C : Cat.{u,v}) (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d)
    {h : Hom W (Double.power (geo (horn d j)) C.object)}
    (t : Diagrams.Fill (embed (hornInSimplex d j)) h) :
    nerveFill C j lo hi h = t :=
  Strict.uniqueFill (onNerve C j lo hi) t

theorem nerveNatural (C : Cat.{u,v}) (j : Fin (d+1)) (lo : 0 < j.val) (hi : j.val < d)
    (h : Hom W (Double.power (geo (horn d j)) C.object)) {V : Double} (f : Hom V W) :
    Diagrams.pull (nerveFill C j lo hi h) f = nerveFill C j lo hi (h.comp f) := rfl

variable (k : Split.Side)

/-- A literal computation of the chosen all-horn inverse on the
two 3-horns. It agrees with the fixed-boundary construction. -/
theorem tetrahedron_at (C : Cat.{u,v}) (h : Hom W (Double.power (geo k.rim) C.object)) :
    nerveFill C k.index (by cases k <;> decide) (by cases k <;> decide) h =
      down (h := h) (Strict.choose (i := k.inc) (uniqueProduct k.index C.rs55Inverse) (hat k h)) :=
  rfl

theorem tetrahedron_up (C : Cat.{u,v}) (h : Hom W (Double.power (geo k.rim) C.object)) :
    up (k := k) (nerveFill C k.index (by cases k <;> decide) (by cases k <;> decide) h) =
      Strict.choose (i := k.inc) (uniqueProduct k.index C.rs55Inverse) (hat k h) :=
  (Strict.uniqueFill (i := k.inc) (uniqueProduct k.index C.rs55Inverse) _).symm

end RSTT.Simplicial.Transfer.Geometric
