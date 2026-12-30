import Diagrams.Geometry
import ReedyModel.Restriction

/-!
# Conditional transfer of the two open arrows of Theorem 5.5

A comparison of two classifiers is needed at the chosen input. The
comparison of the restriction-equivalence predicate with the HCFP test
and the construction of a realization from coordinates are theorems.
-/
namespace RSTT.Simplicial.Split
open Transfer Double Families Classifying Descent Ordinary Transfer.Reedy
open LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

namespace Restriction
variable {B E X : Double.{u}} {p : Hom E B}
  {I : Cube sig} {D F : Shape I} (i : Shape.Inclusion theory D F)

theorem contraction_fib {P : Paths p} (hp : Fib p) (h : Valid P) : Fib P.predicate :=
  sum_fib hp (function_fib hp h.endpoints)

/-- The type in X whose sections are exactly the internal restriction
equivalences. -/
def test (a : Hom X B) (hp : Fib p) : TypeOver X :=
  let Q := paths (parameter D hp)
  let R := paths (fibers i hp)
  ⟨⟨_,_,function (maps D p) R.predicate,
    function_fib (parameter D hp).ok (contraction_fib (fibers i hp).ok (paths_valid _))⟩,
    (encode (p := maps D p) (a := code D p a)
      (Paths.code (sum (maps F p) Q.q) (Fibers.name (morphism i p a)))).map⟩

abbrev atObject (h : IsReedyFibrant (obj E)) : TypeOver Split.terminal.{u} :=
  test horn₂₁InSimplex (.id _) (constant_fib h)
end Restriction

namespace Geometry
variable {Γ : Context theory.bare} {A : Ty sig Γ.n Γ.m}
  {D : Coordinates theory.bare Split.model.{u}} {B E W : Double.{u}} {p : Hom E B}

/-- Apply the two interpreted arrows in any open context. -/
theorem open55 (t : IsType Γ.base Γ.tel A) (L : D.Equations)
    (g : Double.Hom W (D.obj Γ)) (S : TypeOver W) (a : Double.Hom W B) (hp : Fib p)
    (f : Matches (Γ := Γ) D (Segal.theorem55 t).1 g S (Restriction.test horn₂₁InSimplex a hp))
    (r : Matches (Γ := Γ) D (Segal.theorem55 t).2 g (Restriction.test horn₂₁InSimplex a hp) S) :
    Nonempty S.Value ↔ Triv (Fibers.total (Restriction.morphism horn₂₁InSimplex p a)) :=
  (theorem55 (Γ := Γ) t L g _ _ f r).trans (Restriction.open_test _ _ hp)

/-- The external Segal predicate at a specified object. -/
theorem segal55 (t : IsType Γ.base Γ.tel A) (L : D.Equations)
    (g : Double.Hom Split.terminal (D.obj Γ)) (S : TypeOver Split.terminal)
    (h : IsReedyFibrant (obj E))
    (f : Matches (Γ := Γ) D (Segal.theorem55 t).1 g S (Restriction.atObject h))
    (r : Matches (Γ := Γ) D (Segal.theorem55 t).2 g (Restriction.atObject h) S) :
    Nonempty S.Value ↔ IsSegalSpace (obj E) :=
  (theorem55 (Γ := Γ) t L g _ _ f r).trans (Restriction.transfer55 h)

end Geometry
end
end RSTT.Simplicial.Split
