import DependentTransfer.Evaluation

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

/- Dependent sum comprehension is isomorphic to iterated comprehension.
This comparison does not require a chosen base point. -/
namespace Pairs
variable {V : Double.{u}} (A : FamilyAt V) (C : FamilyAt A.total)
abbrev S := A.sigma C

def close : Hom C.total (S A C).total :=
  let g := A.projection.comp C.projection
  let z := (fresh A.forget).pull C.projection
  let v := fresh C.forget
  Sec.extend g (p := (S A C).d.p) (a := (S A C).name)
    ⟨(tuple (b := C.name.comp (Probe.up A g)) z v).map,
      (tuple (b := C.name.comp (Probe.up A g)) z v).lies.trans (Split.name_pull C.name g)⟩

abbrev u := (S A C).projection
def point : ((A.pull (u A C)).sigma (C.pull (Probe.up A (u A C)))).Value :=
  ⟨(fresh (S A C).forget).map,
    (fresh (S A C).forget).lies.trans (Split.name_pull C.name (u A C)).symm⟩

def expand : Hom (S A C).total C.total :=
  let g := u A C
  let z := point A C
  Sec.extend (Sec.extend g (Split.first (b := C.name.comp (Probe.up A g)) z))
    (Split.second (b := C.name.comp (Probe.up A g)) z)

theorem open_close : (expand A C).comp (close A C) = .id _ := rfl

theorem close_open : (close A C).comp (expand A C) = .id _ := by
  apply Hom.ext
  intro m n x
  have h := Hom.at (fresh (S A C).forget).lies x
  exact Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h.symm rfl)) rfl)))

open CategoryTheory
def iso : obj (S A C).total ≅ obj C.total where
  hom := map (expand A C)
  inv := map (close A C)
  hom_inv_id := congrArg map (close_open A C)
  inv_hom_id := congrArg map (open_close A C)

end Pairs

variable (I : Input.{u}) (a : Hom terminal I.X)
open CategoryTheory YonedaArrowComparison
def presentation : obj (U I a).total ≅ arrows (obj I.X) (Native.vertex a) :=
  Pairs.iso (T I) (out I a) ≪≫ (Lines.presentation I a).iso

theorem center_eq : (Pairs.expand (T I) (out I a)).comp (center I a) = Lines.unit I a :=
  Lines.point_eq I a

theorem unit_eq : VerticalSlice.vertex (center I a) ≫ (presentation I a).hom =
    constantArrowPoint (obj I.X) (Native.vertex a) := by
  rw [presentation, Iso.trans_hom,← Category.assoc]
  have w : VerticalSlice.vertex (center I a) ≫ (Pairs.iso (T I) (out I a)).hom =
      ArrowColumns.point (Lines.unit I a) := congrArg ArrowColumns.point (center_eq I a)
  rw [w]
  exact (Lines.presentation I a).identity

end
end RSTT.Simplicial.Split.External.DepTransfer
