import Reedy.Display

/-! Changing the context preserves the name of a boundary and the
represented section. All three equalities live in the diagram category. -/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u

open RSTT.Simplicial.Families MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Families.Extension
variable {K L : Space.{0}} {E P W V : Double.{u}} {p : Hom E P} {i : Map K L}
  {a : Hom (prod W (horiz L)) P} {b : Sec p (a.comp (base W (horizontal i)))}

theorem changeName (b : Sec p (a.comp (base W (horizontal i)))) (g : Hom V W) :
    map g ≫ map (name (i := horizontal i) b) =
      map (name (i := horizontal i) (a := a.comp (over g (horiz L)))
        (b.pull (over g (horiz K)))) :=
  congrArg map (name_pull (i := horizontal i) b g).symm

theorem changeTerm (t : Term (i := horizontal i) b) (g : Hom V W) :
    map g ≫ map t.map = map (reindex t g).map := rfl

theorem boundaryValue (t : Term (i := horizontal i) b) (x : Hom W (horiz K)) :
    map (eval t ((horizontal i).comp x)).map =
      map (pair (.id _) x) ≫ map b.map :=
  congrArg (fun s => map s.map) (eval_boundary t x)

end
end RSTT.Simplicial.Transfer.Reedy
