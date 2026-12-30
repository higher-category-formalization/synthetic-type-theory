import RezkGeometry.Rezk
import ReedyYoneda.Native
import FiniteApplications
import SpaceCompleteness

/-! Interpreted Rezk types at the free type parameter. The classifier of small
spaces lives one level above its fibers. The two classifying diagrams of
finite pointed sets also test different ambient levels. -/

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

/-- Inhabitance at the actual interpretation of the internal §10 predicate. -/
abbrev RealizesRezk {X : Double.{u}} (h : IsReedyFibrant (obj X)) : Prop :=
  Nonempty (Classified.interpretation h (Internal.rezkForm Classified.baseForm)).Value

section Native
variable {Y : BisimplicialSet.{u}}

/-- Supply the fibrancy input after putting an HCFP object in split coordinates. -/
theorem reedy (h : IsReedyFibrant Y) : IsReedyFibrant (obj (dataOf Y)) := by
  rw [External.Native.presented]
  exact h

theorem comparison (h : IsReedyFibrant Y) :
    RealizesRezk (reedy h) ↔ IsCompleteSegalSpaceSpec Y := by
  refine (Classified.rezk_iff (reedy h)).trans ?_
  rw [External.Native.presented]

theorem ofCSS (c : IsCompleteSegalSpaceSpec Y) : RealizesRezk (reedy c.1.1) :=
  (comparison c.1.1).mpr c

/-- A single closed witness supplies its reindexing over any parameter. -/
theorem atParameter (c : IsCompleteSegalSpaceSpec Y) {W : Double.{u}} (g : Hom W terminal) :
    Nonempty ((Classified.interpretation (reedy c.1.1)
      (Internal.rezkForm Classified.baseForm)).pull g).Value := by
  obtain ⟨a⟩ := ofCSS c
  exact ⟨a.pull g⟩

end Native

/-- A direct instance at the classifier in the split model. -/
theorem spaces : RealizesRezk DirectedUniverse.fibrant.{u} :=
  (Classified.rezk_iff DirectedUniverse.fibrant).mpr DirectedUniverse.Completeness.css

/-- Classifying diagrams retain the entire groupoid of isomorphisms vertically. -/
theorem ordinary (C : Type u) [CategoryTheory.SmallCategory C] :
    RealizesRezk (reedy (ClassifyingDiagram.complete C).1.1) :=
  ofCSS (ClassifyingDiagram.complete C)

theorem skeleton : RealizesRezk (reedy (ClassifyingDiagram.complete Size).1.1) :=
  ordinary Size

theorem allPointed : RealizesRezk (reedy (ClassifyingDiagram.complete All).1.1) :=
  ordinary All

end
end RSTT.Simplicial.Split.RezkExamples
