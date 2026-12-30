import HornLifts.Preserving.VerticalIso

/-! Natural markings identify the enrichment with the actual bifibrant presentation. -/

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

open HomotopicalAlgebra Straightening.Enriched
attribute [local instance] kanQuillenModelCategory sharpSliceOrdinaryEnrichment sliceModel

def markFamily (P : Family B.op) : cocartCategory B :=
  ULift.up (⟨natObj P.cart, isCofibrant_markedSSetOver B.op (models B.op).sliceCof _,
    Straightening.slice_fibrant (models B.op).sliceCof (models B.op).sliceWeak
      (isCartesianFibrant_natural _ P.cart)⟩ : BifibrantObject (MarkedSSetOver B.op))

def inducedMap {V C : Type (u+1)} [EnrichedCategory SSet.{u} C] (f : V → C) :
    letI := induce f
    EnrichedFunctor SSet.{u} V C :=
  letI := induce f
  { obj := f, map := fun _ _ => 𝟙 _, map_id := fun _ => Category.comp_id _
    map_comp := fun _ _ _ => by
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      rfl }

def fromBifibrant {C V : Type (u+1)} [Category.{u} C] [ModelCategory C]
    [EnrichedCategory SSet.{u} C] (f : V → ULift.{u+1} (BifibrantObject C)) :
    letI := induce (fun x => (f x).down.obj)
    simplicialEnrichmentULift.{u,u+1} V ⟶ bifibrantSimplicialCategory.{u,u+1,u,u+1} C := by
  letI := uliftEnrichment.{u,u+1,u+1} (BifibrantObject C)
  letI := induce f
  exact simplicialEnrichmentULiftMap.{u,u+1} V (inducedMap f)

def markFunctor (B : SSet.{u}) : families B.op ⟶ cocartCategory B :=
  fromBifibrant (C := MarkedSSetOver B.op) (V := Family B.op) (markFamily (B := B))

def unmark (V : cocartCategory B) : Family B.op := by
  have h : IsCartesianFibrant V.down.obj := by
    have h := fibrant (B := B) ((coherentNerveVertexEquiv (cocartCategory B)).symm V)
    rw [marked,Equiv.apply_symm_apply] at h
    exact h
  exact ⟨V.down.obj.left.obj,V.down.obj.hom.hom,h.exists_eq_natural.choose⟩

theorem unmark_mark (P : Family B.op) : unmark (B := B) (markFamily (B := B) P) = P := rfl

theorem mark_unmark (V : cocartCategory B) :
    markFamily (B := B) (unmark (B := B) V) = V := by
  have h : IsCartesianFibrant V.down.obj := by
    have h := fibrant (B := B) ((coherentNerveVertexEquiv (cocartCategory B)).symm V)
    rw [marked,Equiv.apply_symm_apply] at h
    exact h
  have t (Y : MarkedSSetOver B.op) (z : IsCartesianFibrant Y) :
      natObj z.exists_eq_natural.choose = Y := by
    have eq := z.exists_eq_natural.choose_spec
    symm
    refine CostructuredArrow.obj_ext (S := 𝟭 MarkedSSet.{u}) (T := sharp.obj B.op) _ _ eq ?_
    apply MarkedSSet.hom_ext
    have e : (eqToHom eq).hom = 𝟙 Y.left.obj := by
      change MarkedSSet.forget.map (eqToHom eq) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom eq).hom ≫ Y.hom.hom = Y.hom.hom
    rw [e,Category.id_comp]
  apply ULift.ext
  have e := t _ h
  have k {X Y : BifibrantObject (MarkedSSetOver B.op)} (h : X.obj = Y.obj) : X = Y := by
    cases X
    cases Y
    cases h
    rfl
  exact k e

theorem mark_bijective (B : SSet.{u}) : Function.Bijective (markFunctor B).obj :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun V => unmark (B := B) V,fun P => unmark_mark (B := B) P,
      fun V => mark_unmark (B := B) V⟩

instance mark_isIso (B : SSet.{u}) : IsIso (markFunctor B) :=
  enriched_iso (markFunctor B) (mark_bijective B) (fun P Q => by
    change IsIso (SSet.uliftFunctor.{u+1,u}.map (𝟙 (Maps (show Family B.op from P).cart
      (show Family B.op from Q).cart)))
    rw [CategoryTheory.Functor.map_id]
    infer_instance)

end RSTT.Grothendieck.HornLifts.Diagrams
