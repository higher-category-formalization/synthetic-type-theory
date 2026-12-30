import SpaceFamilies.Vertical

/-! The relative extension problem over an ordinary name. The left
test on the entire decoded product is necessary as well as sufficient. -/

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

variable {X A B : Double.{u+1}} (h : IsReedyFibrant (obj X))

def ordinary : Hom (witness h).total (names X) :=
  (includeNames X).comp (witness h).projection

theorem coverage {i : Hom A B} (hi : Mono (map i)) (a : Hom B (names X))
    (s : Hom A (witness h).total) (e : (ordinary h).comp s = a.comp i) :
    (∃ t : Hom B (witness h).total, t.comp i = s ∧ (ordinary h).comp t = a) ↔
      IsReedyLeftFibration (map (projection (uncurry a))) := by
  rw [← factor_probe]
  constructor
  · rintro ⟨t,_,r⟩
    exact ⟨(witness h).projection.comp t,r⟩
  · rintro ⟨b,r⟩
    have eq : (witness h).projection.comp s = b.comp i :=
      include_cancel (e.trans (congrArg (fun k => Hom.comp k i) r.symm))
    have q := witness_trivial h
    rw [Triv, isReedyTrivialFibration_iff_rlp_monomorphisms] at q
    have l : Lifts i (witness h).projection := (lifting _ _).mpr (q _ hi)
    obtain ⟨t,k,u⟩ := l s b eq
    exact ⟨t,k,(congrArg (includeNames X).comp u).trans r⟩


end
end RSTT.Simplicial.SpaceFamilies
