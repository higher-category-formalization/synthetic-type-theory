import ReedyModel.Parameter.Spine
import ReedyModel.Restriction
import Reedy.Delta
import LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

/-!
# A representation of fixed-source paths

The hypotheses describe the functor of generalized elements of the
synthetic path object, together with its target and its constant path.
-/
open CategoryTheory Opposite
open scoped Simplicial MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
open LeanFormalizations.Quasicategories

namespace RSTT.Simplicial.Split.Parameter.ArrowColumns
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {X A : Double.{u}}

abbrev Based (a : Hom terminal X) (W : Double.{u}) :=
  {z : Pasting.Path W X // Pasting.src z = a.comp (Split.forget W)}

structure Presentation (a : Hom terminal X) (f : Hom A X) (i : Hom terminal A) where
  e : ∀ W : Double.{u}, Hom W A ≃ Based a W
  natural : ∀ {W U : Double.{u}} (b : Hom W A) (k : Hom U W),
    (e U (b.comp k)).val = (e W b).val.comp (over k Pasting.Line)
  target : ∀ {W : Double.{u}} (b : Hom W A), Pasting.tgt (e W b).val = f.comp b
  unit : (e terminal i).val = a.comp (fst _ _)

abbrev point (a : Hom terminal X) : vertexObject ⟶ obj X :=
  Restriction.terminalObject.from vertexObject ≫ map a

abbrev vertex (a : Hom terminal X) : Vertex (obj X) :=
  vertexMapEquiv (obj X) (point a)

def boxAt (m n : ℕ) : Double.{u} where
  level j k := ULift.{u} ((rectangle m n).level j k)
  pull θ η z := ⟨(rectangle m n).pull θ η z.down⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

variable {m n j k : ℕ}

def postBox (θ : Transfer.Arrow j m) (η : Transfer.Arrow k n) :
    Hom (boxAt.{u} j k) (boxAt.{u} m n) where
  app z := ⟨(post θ η).app z.down⟩
  nat _ _ _ := rfl

def sectionAt (x : X.level m n) : Hom (boxAt.{u} m n) X where
  app z := X.pull z.down.1 z.down.2 x
  nat _ _ _ := (X.comp _ _ _ _ _).symm

def represent (X : Double.{u}) (m n : ℕ) : X.level m n ≃ Hom (boxAt.{u} m n) X where
  toFun := sectionAt
  invFun z := z.app ⟨top m n⟩
  left_inv x := X.id x
  right_inv f := Hom.ext fun z => (f.nat z.down.1 z.down.2 ⟨top m n⟩).symm

theorem section_pull (x : X.level m n)
    (θ : Transfer.Arrow j m) (η : Transfer.Arrow k n) :
    sectionAt (X.pull θ η x) = (sectionAt x).comp (postBox θ η) :=
  Hom.ext fun z => X.comp θ η z.down.1 z.down.2 x

theorem section_const (a : Hom terminal X) (m n : ℕ) :
    sectionAt (a.app (m := m) (n := n) PUnit.unit) =
      a.comp (Split.forget (boxAt m n)) :=
  Hom.ext fun z => (a.nat z.down.1 z.down.2 PUnit.unit).symm

theorem start_zero :
    (Simplex.iso 1).toMap.app (Geometric.constAt (m := 0) 0) =
      Pasting.start.app (m := 0) (n := 0) () := by rfl

theorem finish_one :
    (Simplex.iso 1).toMap.app (Geometric.constAt (m := 0) 1) =
      Pasting.finish.app (m := 0) (n := 0) () := by rfl

theorem start (m n : ℕ) :
    (Simplex.iso 1).toMap.app (Geometric.constAt (m := m) 0) =
      Pasting.start.app (m := m) (n := n) () := by
  let g : Transfer.Arrow m 0 := Geometric.constAt 0
  exact ((Simplex.iso 1).toMap.nat g (Geometric.constAt (m := 0) 0)).trans
    ((congrArg (fun z => Pasting.Line.pull g (Geometric.constAt (m := n) (d := 0) 0) z)
      start_zero).trans (Pasting.start.nat g (Geometric.constAt (m := n) (d := 0) 0) ()).symm)

theorem finish (m n : ℕ) :
    (Simplex.iso 1).toMap.app (Geometric.constAt (m := m) 1) =
      Pasting.finish.app (m := m) (n := n) () := by
  let g : Transfer.Arrow m 0 := Geometric.constAt 0
  exact ((Simplex.iso 1).toMap.nat g (Geometric.constAt (m := 0) 1)).trans
    ((congrArg (fun z => Pasting.Line.pull g (Geometric.constAt (m := n) (d := 0) 0) z)
      finish_one).trans (Pasting.finish.nat g (Geometric.constAt (m := n) (d := 0) 0) ()).symm)

end
end RSTT.Simplicial.Split.Parameter.ArrowColumns
