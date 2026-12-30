import ClosedGeometry.Binder

/-! Read an edge or a triangle of a closed family relative to its display. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Parameter.Pasting
open Classified (Edges fits wall_iff bottomFace sideFace longFace)
open Binder
variable {W V : Double.{u}} (h : FamilyAt terminal.{u})

namespace Segment
variable (x y : Hom W h.total)

def type : FamilyAt W := extension h endIn (ends x y)

abbrev down := (type h x y).projection

def read (q : Hom V (type h x y).total) : Path V h.total := readAt h endIn (ends x y) q

theorem fromPoint (q : Hom V (type h x y).total) :
    src (read h x y q) = x.comp ((down h x y).comp q) :=
  ((Pasting.endpoints _ _ _ _).mp (wallAt h endIn (ends x y) q)).1

theorem toPoint (q : Hom V (type h x y).total) :
    tgt (read h x y q) = y.comp ((down h x y).comp q) :=
  ((Pasting.endpoints _ _ _ _).mp (wallAt h endIn (ends x y) q)).2

variable (g : Hom V W) (f : Path V h.total)
  (a : src f = x.comp g) (b : tgt f = y.comp g)

def make : Hom V (type h x y).total :=
  fillAt h endIn (ends x y) g f ((Pasting.endpoints _ _ _ _).mpr ⟨a,b⟩)

theorem computes : read h x y (make h x y g f a b) = f :=
  read_fill h _ _ _ _ _

end Segment

abbrev edge (x y : Hom W h.total) := Segment.type h x y

def cell (d : Edges W h.total) := extension h Segal.rimIn d.rim

abbrev read (d : Edges W h.total) (b : Hom V (cell h d).total) :=
  readAt h Segal.rimIn d.rim b

theorem restriction (d : Edges W h.total) (b : Hom V (cell h d).total) :
    fits d ((cell h d).projection.comp b) (read h d b) :=
  (wall_iff d _ _).mp (wallAt h Segal.rimIn d.rim b)

def realize (d : Edges W h.total) (a : Hom V W) (r : Hom (prod V Triangle) h.total)
    (q : fits d a r) : Hom V (cell h d).total :=
  fillAt h Segal.rimIn d.rim a r ((wall_iff d a r).mpr q)

theorem recover (d : Edges W h.total) (a : Hom V W) (r : Hom (prod V Triangle) h.total)
    (q : fits d a r) : read h d (realize h d a r q) = r :=
  read_fill h Segal.rimIn d.rim _ _ _


end
end RSTT.Simplicial.Split.ClosedGeometry
