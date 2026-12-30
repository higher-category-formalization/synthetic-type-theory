import SpaceFamilies

/-! The boundary test with its original map into HCFP's function space. -/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.Simplicial.SpaceFamiliesPilot
open SpaceFamilies Transfer Transfer.Double Transfer.Reedy DirectedUniverse

universe u
noncomputable section
variable {X : Double.{u+1}} (h : IsReedyFibrant (obj X))

theorem boundary (n : ℕ) (s : (SSet.boundary n).toSSet ⟶ W h)
    (f : Δ[n] ⟶ verticalMappingObject (obj X) (obj Spaces.{u}))
    (e : s ≫ forgetWitness h = (SSet.boundary n).ι ≫ f) :
    ∃ t : Δ[n] ⟶ W h, (SSet.boundary n).ι ≫ t = s ∧
      f = t ≫ forgetWitness h ∧
      verticalMappingFamilyEquiv (obj X) (obj Spaces) Δ[n] f =
        express ((uncurry (Probe.code h t)).comp (Power.turn X (verticalParameter Δ[n]))) := by
  obtain ⟨t,r,q⟩ := relative h _ s f e
  exact ⟨t,r,q.symm, q ▸ Probe.family h t⟩

#print axioms boundary
end
end RSTT.Simplicial.SpaceFamiliesPilot
