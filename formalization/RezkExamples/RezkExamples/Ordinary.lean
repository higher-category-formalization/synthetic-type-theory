import RezkExamples.Core
import RezkGeometry.Transfer

/-! On an ordinary classifying diagram, inhabitance of each of the three
interpreted predicates amounts to invertibility of all ordinary arrows. -/

open LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison

namespace RSTT.Simplicial.Split.RezkExamples
open Transfer Transfer.Double Transfer.Reedy
open RSTT.ClassifyingDiagram.Pointed (Size All)
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
set_option maxRecDepth 4096

open CategoryTheory

/-- RS 10.10 with HCFP's input and output types. The proof uses the
interpreted synthetic implications in both directions. -/
theorem theorem1010 {Y : BisimplicialSet.{u}} (r : IsReedyFibrant Y) :
    Groupoidal.DiscreteTest Y ↔
      IsCompleteSegalSpaceSpec Y ∧ IsGroupoid (rowZero.obj Y).HomotopyCategory := by
  have t := Classified.transfer (reedy r)
  unfold Classified.Group at t
  rw [External.Native.presented] at t
  exact t

variable {X : Double.{u}} (h : IsReedyFibrant (obj X))

abbrev RealizesDiscrete :=
  Nonempty (Classified.interpretation h (Segal.discreteForm Classified.baseForm)).Value

abbrev RealizesGroup :=
  Nonempty (Classified.interpretation h (Fillers.groupForm Classified.baseForm)).Value

abbrev RealizesInverses :=
  Nonempty (Classified.interpretation h (Fillers.allForm Classified.baseForm)).Value

theorem inverses (c : IsCompleteSegalSpaceSpec (obj X)) :
    RealizesInverses h ↔ Classified.Group X :=
  (Classified.valid_iff h _).symm.trans
    ((Classified.all_arrows h).trans (Classified.edge_group h c))

variable (C : Type u) [SmallCategory C]

abbrev ordinaryInput := reedy (ClassifyingDiagram.complete C).1.1

theorem ordinaryCSS : IsCompleteSegalSpaceSpec (obj (dataOf (ClassifyingDiagram.diagram C))) :=
  (Classified.rezk_iff (ordinaryInput C)).mp (ordinary C)

theorem geometric :
    Groupoidal.DiscreteTest (obj (dataOf (ClassifyingDiagram.diagram C))) ↔ IsGroupoid C := by
  rw [External.Native.presented]
  exact ClassifyingDiagram.FiniteApplication.criterion C

theorem discrete : RealizesDiscrete (ordinaryInput C) ↔ IsGroupoid C :=
  (Classified.discrete_iff (ordinaryInput C)).trans (geometric C)

/-- Use both transferred implications of 10.10. -/
theorem group : RealizesGroup (ordinaryInput C) ↔ IsGroupoid C :=
  (Classified.group_iff (ordinaryInput C)).trans
    ((Classified.transfer (ordinaryInput C)).symm.trans (geometric C))

theorem allArrows : RealizesInverses (ordinaryInput C) ↔ IsGroupoid C :=
  (inverses (ordinaryInput C) (ordinaryCSS C)).trans
    ((and_iff_right (ordinaryCSS C)).symm.trans
      ((Classified.transfer (ordinaryInput C)).symm.trans (geometric C)))

theorem groupoid (G : Type u) [Groupoid.{u} G] :
    RealizesRezk (ordinaryInput G) ∧ RealizesDiscrete (ordinaryInput G) ∧
      RealizesInverses (ordinaryInput G) :=
  ⟨ordinary G, (discrete G).mpr inferInstance, (allArrows G).mpr inferInstance⟩

theorem distinction (n : ¬ IsGroupoid C) :
    RealizesRezk (ordinaryInput C) ∧ ¬ RealizesDiscrete (ordinaryInput C) ∧
      ¬ RealizesInverses (ordinaryInput C) :=
  ⟨ordinary C, fun d => n ((discrete C).mp d), fun a => n ((allArrows C).mp a)⟩

theorem skeletalDistinction :
    RealizesRezk (ordinaryInput Size) ∧ ¬ RealizesDiscrete (ordinaryInput Size) ∧
      ¬ RealizesInverses (ordinaryInput Size) :=
  distinction Size ClassifyingDiagram.FiniteApplication.notGroupoid

theorem fullDistinction :
    RealizesRezk (ordinaryInput All) ∧ ¬ RealizesDiscrete (ordinaryInput All) ∧
      ¬ RealizesInverses (ordinaryInput All) :=
  distinction All (fun h => ClassifyingDiagram.FiniteApplication.allPointed
    ((ClassifyingDiagram.FiniteApplication.criterion All).mpr h))

end
end RSTT.Simplicial.Split.RezkExamples
