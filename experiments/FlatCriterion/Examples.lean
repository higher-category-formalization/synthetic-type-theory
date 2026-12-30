import FlatCriterion
/-! Existence of a weak counit already suffices. Universal
quantification over extensions is nonvacuous. -/
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Reedy
open RSTT.Simplicial.DirectedUniverse.Modal RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Split RSTT.RezkComparison.GroupoidAxes
namespace RSTT.FlatPilot
universe u
variable {X : Double.{u}} (h : Fib (terminalMap X))
include h

theorem exists_iff :
    (∃ (R : Flat X) (e : Double.Hom R.total X),
      e.comp R.unit = OpenCodes.Geometry.forget X ∧ Levelwise e) ↔
      GroupoidalCSS (obj X) := by
  constructor
  · rintro ⟨R,e,b,w⟩
    exact (FlatCriterion.groupoidal_iff h R b).mp w
  · intro g
    obtain ⟨e,b⟩ := Flat.counit (resolve X) h
    exact ⟨resolve X,e,b,(FlatCriterion.groupoidal_iff h _ b).mpr g⟩

theorem forall_iff :
    (∀ (R : Flat X) (e : Double.Hom R.total X),
      e.comp R.unit = OpenCodes.Geometry.forget X → Levelwise e) ↔
      GroupoidalCSS (obj X) := by
  constructor
  · intro u
    obtain ⟨e,b⟩ := Flat.counit (resolve X) h
    exact (exists_iff h).mp ⟨resolve X,e,b,u _ e b⟩
  · exact fun g R _ b => (FlatCriterion.groupoidal_iff h R b).mpr g

#print axioms exists_iff
#print axioms forall_iff
end RSTT.FlatPilot
