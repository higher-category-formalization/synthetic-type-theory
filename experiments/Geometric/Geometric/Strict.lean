import Geometric.Comparison
import Simplicial.Comparison

/-!
# Strict filling transfers along a retract

The test here is stronger than the lifting condition of Appendix A.
A chosen inverse to restriction of powers supplies unique extensions
at every parameter. The two commuting squares of the ordinary retract
give the two equations needed for the inverse on the smaller weight.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double
universe u v w x y

namespace Strict

variable {K : Double.{u}} {L : Double.{v}} {X : Double.{w}} {W : Double.{x}}
  {i : Hom K L} (r : Inverse (restrict i X))

def fill (f : Hom (prod W K) X) : Hom (prod W L) X :=
  uncurry (r.inv.comp (curry f))

theorem computes (f : Hom (prod W K) X) :
    (fill r f).comp (tensor (.id W) i) = f := by
  have h : (restrict i X).comp (r.inv.comp (curry f)) = curry f :=
    Hom.ext fun z => Hom.at r.right ((curry f).app z)
  exact (congrArg uncurry h).trans (uncurry_curry _)

theorem unique (f : Hom (prod W L) X) :
    fill r (f.comp (tensor (.id W) i)) = f := by
  have h : r.inv.comp ((restrict i X).comp (curry f)) = curry f :=
    Hom.ext fun z => Hom.at r.left ((curry f).app z)
  exact (congrArg uncurry h).trans (uncurry_curry _)

include r in
theorem cancel {f g : Hom (prod W L) X}
    (e : f.comp (tensor (.id W) i) = g.comp (tensor (.id W) i)) : f = g :=
  (unique r f).symm.trans ((congrArg (fill r) e).trans (unique r g))

end Strict

namespace Retract

variable {A : Space.{u}} {B : Space.{v}} {C : Space.{w}} {D : Space.{x}}
  {i : Map A B} {j : Map C D} (r : Retract i j) (X : Double.{y})

theorem cut_power :
    (restrict (horizontal j) X).comp (restrict (horizontal r.cut) X) =
      (restrict (horizontal r.rimCut) X).comp (restrict (horizontal i) X) :=
  Hom.ext fun z => Hom.ext fun u => congrArg z.app (Prod.ext rfl (r.cut_comm u.2))

theorem diag_power :
    (restrict (horizontal i) X).comp (restrict (horizontal r.diagonal) X) =
      (restrict (horizontal r.rimDiagonal) X).comp (restrict (horizontal j) X) :=
  Hom.ext fun z => Hom.ext fun u => congrArg z.app (Prod.ext rfl (r.diagonal_comm u.2))

theorem full_retract :
    (restrict (horizontal r.diagonal) X).comp (restrict (horizontal r.cut) X) = .id _ :=
  Hom.ext fun z => Hom.ext fun u => congrArg z.app (Prod.ext rfl (r.fixed u.2))

theorem rim_retract :
    (restrict (horizontal r.rimDiagonal) X).comp (restrict (horizontal r.rimCut) X) = .id _ :=
  Hom.ext fun z => Hom.ext fun u => congrArg z.app (Prod.ext rfl (r.rimFixed u.2))

/-- Precompose the input with the cut on the union. After extending to
the full product, restrict to the diagonal. -/
def inverse (s : Inverse (restrict (horizontal j) X)) :
    Inverse (restrict (horizontal i) X) where
  inv := (restrict (horizontal r.diagonal) X).comp
    (s.inv.comp (restrict (horizontal r.rimCut) X))
  left := Hom.ext fun z =>
    (congrArg (restrict (horizontal r.diagonal) X).app
      ((congrArg s.inv.app (Hom.at (r.cut_power X) z).symm).trans
        (Hom.at s.left _))).trans (Hom.at (r.full_retract X) z)
  right := Hom.ext fun z =>
    (Hom.at (r.diag_power X) (s.inv.app ((restrict (horizontal r.rimCut) X).app z))).trans
      ((congrArg (restrict (horizontal r.rimDiagonal) X).app (Hom.at s.right _)).trans
        (Hom.at (r.rim_retract X) z))

end Retract
end RSTT.Simplicial.Transfer.Geometric
