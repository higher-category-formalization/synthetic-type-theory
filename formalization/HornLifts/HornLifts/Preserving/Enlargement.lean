import HornLifts.Preserving.Composition

/-! Enrich families using their natural markings, then forget down to vertical markings. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

attribute [local instance] sharpSliceOrdinaryEnrichment

@[implicit_reducible] def induce {V C : Type (u+1)} [EnrichedCategory SSet.{u} C] (f : V → C) :
    EnrichedCategory SSet.{u} V where
  Hom P Q := (f P ⟶[SSet.{u}] f Q)
  id P := eId SSet.{u} (f P)
  comp P Q R := eComp SSet.{u} (f P) (f Q) (f R)
  id_comp P Q := e_id_comp SSet.{u} (f P) (f Q)
  comp_id P Q := e_comp_id SSet.{u} (f P) (f Q)
  assoc P Q R U := e_assoc SSet.{u} (f P) (f Q) (f R) (f U)

instance Family.enrichment (B : SSet.{u}) : EnrichedCategory SSet.{u} (Family B) :=
  induce (fun P => natObj P.cart)

private theorem id_eq : eId SSet.{u} (C := MarkedSSetOver B) = sharpMapOverId := by rfl

private theorem comp_eq : eComp SSet.{u} (C := MarkedSSetOver B) = sharpMapOverComp := by rfl

def fromInduced {V C : Type (u+1)} [EnrichedCategory SSet.{u} C] (N T : V → C)
    (i : ∀ x y, (N x ⟶[SSet.{u}] N y) ⟶ (T x ⟶[SSet.{u}] T y))
    (h : ∀ x, eId SSet.{u} (N x) ≫ i x x = eId SSet.{u} (T x))
    (k : ∀ x y z, eComp SSet.{u} (N x) (N y) (N z) ≫ i x z =
      (i x y ⊗ₘ i y z) ≫ eComp SSet.{u} (T x) (T y) (T z)) :
    letI := induce N
    EnrichedFunctor SSet.{u} V C :=
  letI := induce N
  { obj := T, map := i, map_id := h, map_comp := k }

private def enhance {V : Type (u+1)} (N T : V → MarkedSSetOver B)
    (i : ∀ x y, (sharpMapOver (N x) (N y) : SSet.{u}) ⟶ (sharpMapOver (T x) (T y) : SSet.{u}))
    (h : ∀ x, sharpMapOverId (N x) ≫ i x x = sharpMapOverId (T x))
    (k : ∀ x y z, sharpMapOverComp (N x) (N y) (N z) ≫ i x z =
      (i x y ⊗ₘ i y z) ≫ sharpMapOverComp (T x) (T y) (T z)) :
    letI := induce N
    EnrichedFunctor SSet.{u} V (MarkedSSetOver B) := by
  refine fromInduced N T i ?_ ?_
  · rw [id_eq]
    exact h
  · rw [comp_eq]
    exact k

def familyFunctor (B : SSet.{u}) : EnrichedFunctor SSet.{u} (Family B) (MarkedSSetOver B) :=
  enhance (fun P : Family B => natObj P.cart) (fun P => presentation P.cart)
    (fun P Q => includeMaps P.cart Q.cart) (fun P => include_id P.cart)
    (fun P Q R => include_comp P.cart Q.cart R.cart)

abbrev families (B : SSet.{u}) := simplicialEnrichmentULift.{u,u+1} (Family B)

abbrev enlarge (B : SSet.{u}) : families B ⟶ ambient B :=
  simplicialEnrichmentULiftMap.{u,u+1} (Family B) (familyFunctor B)

end RSTT.Grothendieck.HornLifts.Diagrams
