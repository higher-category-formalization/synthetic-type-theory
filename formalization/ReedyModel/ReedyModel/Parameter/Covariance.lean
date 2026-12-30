import ReedyModel.Parameter.Lower
import ReedyModel.Parameter.Assignment

/-!
# The split predicate of covariance for an actual external family

The input is a Reedy fibration p : E → X over a Reedy fibrant X. The
source of a lift is a dependent pair consisting of a line and a point
over its first vertex. The extension uses the shape lo in Foundation.
-/
namespace RSTT.Simplicial.Split.Parameter
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

namespace Lift
variable {E X W : Double.{u}} {p : Hom E X}
  (a : Hom W (Extension.Parameters Lower.i p))

def line : Hom (prod W Lower.L) X := uncurry ((Sec.drop _ _).comp a)
def boundary : Sec p ((line a).comp (base W Lower.i)) :=
  ⟨uncurry ((Sec.var _ _).map.comp a),congrArg uncurry (((Sec.var _ _).pull a).lies)⟩

theorem recovers :
    Extension.name (i := Lower.i) (a := line a) (boundary a) = a := by
  apply Hom.ext
  intro m n z
  exact Subtype.ext (Prod.ext
    (Hom.at (curry_uncurry ((Sec.drop _ _).comp a)) z)
    (Hom.at (curry_uncurry ((Sec.var _ _).map.comp a)) z))

def extension (hp : Fib p) : TypeOver W :=
  TypeOver.extension Lower.inside (⟨⟨_,_,p,hp⟩,line a⟩ : TypeOver _)
    (boundary a)

theorem computes (hp : Fib p) :
    extension a hp =
      (⟨⟨_,_,Extension.display Lower.i p,shape_fibration _ p hp⟩,a⟩ : TypeOver W) :=
  congrArg (Family.mk (extension a hp).d) (recovers a)

theorem generic (hp : Fib p) (e : Double.Equiv W (Extension.Parameters Lower.i p)) :
    Nonempty (contract (extension e.hom hp)).Value ↔ IsReedyLeftFibration (map p) := by
  rw [Telescope.contractible,computes]
  exact (Telescope.trivial _ e).trans (Lower.left p hp)

end Lift

namespace Covariance
variable {X E : Double.{u}} {p : Hom E X} (h : IsReedyFibrant (obj X)) (hp : Fib p)

abbrev lines := diagrams (constant h) Segal.line

def asPower : Double.Equiv (lines h).total (Double.power Lower.L X) where
  hom := (fresh (lines h)).map
  inv := Restriction.constantInverse Segal.line X
  left z := Hom.at (Restriction.left_inverse Segal.line X) z
  right _ := rfl

/-- The family parameter evaluated at the initial vertex of the generic line. -/
def initialFiber : TypeOver (lines h).total :=
  ((Assignment.external h hp).pull (lines h).projection).fiber
    ⟨(Lower.source X).comp (asPower h).hom,rfl⟩

def starts : TypeOver terminal.{u} := TypeOver.sigma (lines h) (initialFiber h hp)

def parameter : Double.Equiv (starts h hp).total (Extension.Parameters Lower.i p) :=
  (Telescope.associated (lines h) (initialFiber h hp)).trans
    ((Covariant.Start.change (Telescope.identity E) (asPower h)
      (Telescope.identity X) rfl rfl).trans (Telescope.opposite (Lower.inputs p)))

def liftFamily : TypeOver (starts h hp).total := Lift.extension (parameter h hp).hom hp

def predicate : TypeOver terminal.{u} :=
  TypeOver.pi (starts h hp) (contract (liftFamily h hp))

/-- The open line comes from the first component of the pair. -/
theorem first :
    Lift.line (parameter h hp).hom =
      uncurry ((asPower h).hom.comp (Telescope.firstPoint (lines h) (initialFiber h hp))) :=
  rfl

/-- The prescribed boundary is the second component, weakened in the point scope. -/
theorem second :
    (Lift.boundary (parameter h hp).hom).map =
      (fresh (initialFiber h hp)).map.comp
        ((Telescope.expand (lines h) (initialFiber h hp)).comp
          (fst (starts h hp).total Lower.K)) :=
  Hom.ext fun _ => E.id _

theorem left :
    Nonempty (predicate h hp).Value ↔ IsReedyLeftFibration (map p) :=
  (Telescope.forallAt _ _).trans (Lift.generic hp (parameter h hp))

end Covariance
end
end RSTT.Simplicial.Split.Parameter
