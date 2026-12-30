import Geometric.Tetra
import Geometric.Dependent

/-!
# The operation on diagrams of RS 5.21

The two restrictions on powers act on strict extensions with a
specified boundary. Their composite computes on every parameter
object, including a family given on a rectangle wall.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families Segal

universe u w v
variable {X : Double.{u}} {W : Double.{w}} {V : Double.{v}}

abbrev small (k : Split.Side) (h : Hom W (Double.power (geo k.rim) X)) :=
  Diagrams.Fill (embed (hornInSimplex 3 k.index)) h

def hat (k : Split.Side) (h : Hom W (Double.power (geo k.rim) X)) :=
  (restrict (rimCut k) X).comp h

abbrev big (k : Split.Side) (h : Hom W (Double.power (geo k.rim) X)) :=
  Diagrams.Fill (embed k.inc) (hat k h)

variable {k : Split.Side} {h : Hom W (Double.power (geo k.rim) X)}

def up (t : small k h) : big k h :=
  (tetra k).up t

def down (t : big k h) : small k h :=
  (tetra k).down (a := unique (prod W (geo (simplex 3))))
    (b := Diagrams.boundary (embed (hornInSimplex 3 k.index)) h) t

theorem up_map (t : small k h) : (up t).map = (restrict (cut k) X).comp t.map := rfl

theorem down_map (t : big k h) :
    (down t).map = (restrict (diagonal k) X).comp t.map := rfl

theorem down_up (t : small k h) : down (up t) = t :=
  (tetra k).down_up t

theorem hat_pull (f : Hom V W) : hat k (h.comp f) = (hat k h).comp f := rfl

theorem up_pull (t : small k h) (f : Hom V W) :
    up (Diagrams.pull t f) = Diagrams.pull (up t) f := rfl

theorem down_pull (t : big k h) (f : Hom V W) :
    down (h := h.comp f) (Diagrams.pull t f) = Diagrams.pull (down t) f := rfl

/-- Existence of extensions of any prescribed compatible family of fillers
along a parameter map transfers to the smaller weight. -/
theorem walls (f : Hom V W)
    (extend : ∀ t : big k (h.comp f), ∃ u : big k h, Diagrams.pull u f = t) :
    ∀ t : small k (h.comp f), ∃ u : small k h, Diagrams.pull u f = t := by
  intro t
  obtain ⟨u,e⟩ := extend (up t)
  exact ⟨down u, (down_pull u f).symm.trans
    ((congrArg (fun z => down (h := h.comp f) z) e).trans (down_up t))⟩

/-- Strict uniqueness of the large extensions also descends. -/
theorem uniqueSmall (same : ∀ a b : big k h, a = b) (a b : small k h) : a = b :=
  (down_up a).symm.trans ((congrArg down (same (up a) (up b))).trans (down_up b))

end RSTT.Simplicial.Transfer.Geometric
