import CategoryUniverse.Discrete

/-! A single map on all rectangles, with the prescribed value on the
zero row and an inhabitant of the internal equivalence type. The small
flat space is lifted degree by degree to the size of the code type. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open GroupoidAxes Simplicial.Split.External
open scoped SSet.modelCategoryQuillen
namespace Interval
variable (a b : Val category.{u})

def raise (X : Double.{u}) : Double.{u+1} where
  level m n := ULift.{u+1} (X.level m n)
  pull i j z := ⟨X.pull i j z.down⟩
  id z := congrArg ULift.up (X.id z.down)
  comp i j k l z := congrArg ULift.up (X.comp i j k l z.down)

def promote (X : Double.{u}) : Double.Equiv X (raise X) :=
  ⟨⟨ULift.up,fun _ _ _ => rfl⟩,⟨ULift.down,fun _ _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem raise_space {X : Double.{u}} (h : IsReedyLeftFibration (Reedy.map (terminalMap X))) :
    GroupoidalCSS (Reedy.obj (raise X)) := by
  apply RSTT.FlatComparison.groupoidal terminalObj (p:=Reedy.map (terminalMap (raise X)))
  apply (Simplicial.DirectedUniverse.test_iff _).mp
  intro j f g _
  obtain ⟨l,e,_⟩ := (Simplicial.DirectedUniverse.test_iff _).mpr h j
    ((promote X).inv.comp f) ⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩ rfl
  exact ⟨(promote X).hom.comp l,congrArg (promote X).hom.comp e,Hom.ext fun _ => rfl⟩

local instance (X : SmallQuasicategory.{u}) : X.1.Quasicategory := X.2
abbrev small := resolution (exp (named a).1 (named b).1) (display (named a).1 (named b).1)
abbrev domain := raise (small a b).total

theorem domain_space : GroupoidalCSS (Reedy.obj (domain a b)) :=
  raise_space (constLeft (small a b).weak (Flat.fibrant (small a b)))

def first : rowZero.obj (Reedy.obj (domain a b)) ⟶ arrows a b := internal a b

theorem extend :
    ∃ g : Hom (domain a b) (fixed a b).total, rowZero.map (Reedy.map g) = first a b := by
  obtain ⟨f,h⟩ := extendRow (domain_space a b).1.1.1 (complete a b) (first a b)
  exact ⟨Native.read f,by rw [Native.read_map]; exact h⟩

def dua := (extend a b).choose

theorem computes : rowZero.map (Reedy.map (dua a b)) = first a b :=
  (extend a b).choose_spec

theorem weak : Levelwise (dua a b) := by
  refine (GroupoidAxes.levelwise_iff (domain_space a b) (space a b) _).mpr ?_
  rw [computes]
  exact univalent a b

theorem source_fib : Fib (terminalMap (domain a b)) :=
  (CodesModel.closed _ (domain_space a b).1.1.1).d.ok
theorem target_fib : Fib (terminalMap (fixed a b).total) :=
  (CodesModel.closed _ (complete a b).1.1).d.ok

open Simplicial.Split.Parameter RSTT.FlatCriterion.Internal

theorem directed :
    Nonempty (equivalent (carrier (source_fib a b)) (carrier (target_fib a b))
      (act (source_fib a b) (target_fib a b) (dua a b))).Value :=
  (equivalent_iff _ _ _).mpr (weak a b)

end Interval
end
end RSTT.CategoryUniverse
