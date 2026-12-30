import SpaceFamilies.Coding

/-! The covariance witness over a variable code.

The start context consists of an X-line and an element of the decoded
source. Lift data are retained, including the contracting paths. -/

open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RSTT.Simplicial.SpaceFamilies
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension DirectedUniverse Split.Parameter

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {X : Double.{u+1}} (h : IsReedyFibrant (obj X))

abbrev lines := (Covariance.lines h).pull (Split.forget (diagrams X))

def xLine : Hom (lines h).total (Double.power Lower.L X) :=
  (fresh (lines h)).map

def codedLine : Hom (lines h).total (Double.power Lower.L Spaces.{u}) :=
  curry ((uncurry (lines h).projection).comp
    (Families.pair (fst (lines h).total Lower.L) (uncurry (xLine h))))

def initial : TypeOver (lines h).total :=
  ⟨⟨_,_,pointed,generic_left.1⟩, (Lower.source Spaces).comp (codedLine h)⟩

def starts : TypeOver (diagrams X) := TypeOver.sigma (lines h) (initial h)

def parameters : Hom (starts h).total (Extension.Parameters Lower.i pointed.{u}) :=
  (Lower.inputs pointed).inv.comp
    ((Split.lift pointed (Lower.source Spaces) (codedLine h)).comp
      (Telescope.associated (lines h) (initial h)).hom)

def lifts : TypeOver (starts h).total := Lift.extension (parameters h) generic_left.1

def witness : TypeOver (diagrams X) := TypeOver.pi (starts h) (contract (lifts h))

theorem lifts_trivial : Triv (lifts h).projection := by
  unfold lifts
  rw [Lift.computes]
  exact pull_triv _ ((Lower.left pointed generic_left.1).mpr generic_left)

theorem witness_trivial : Triv (witness h).projection :=
  pi_trivial (contr_trivial (paths_valid (lifts h).d) (lifts_trivial h))

/-- One extension for the entire family, preserving specified proof data
on any subobject. Neither parameter object has to be Reedy fibrant. -/
theorem witness_extend {A B : Double.{u+1}} {i : Hom A B} (hi : Mono (map i))
    (b : Hom B (diagrams X)) (s : ((witness h).pull (b.comp i)).Value) :
    ∃ t : ((witness h).pull b).Value, t.map.comp i = s.map :=
  sections_extend (witness_trivial h) hi b s


end
end RSTT.Simplicial.SpaceFamilies
