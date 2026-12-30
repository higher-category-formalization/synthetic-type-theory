import HornLifts.Marked
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition

/-! # Change of base for family maps -/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap_comp)
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts

variable {B X Y Z T U : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

theorem localEdge_iff (hp : IsCocartesianFibration p) (e : Δ[1] ⟶ X) :
    LocalEdge p e ↔ IsCocartesianEdge p e := by
  have h : IsCartesianFibration (opFunctor.map p) := hp
  have := h.innerFibration
  exact (local_iff _ _).trans ⟨h.isCartesianEdge_of_isLocallyCartesianEdge,
    fun h => IsCartesianEdge.isLocallyCartesianEdge h⟩

theorem edge_pullback {j : X ⟶ Y} {s : X ⟶ T} {g : T ⟶ B}
    (hq : IsCocartesianFibration q) (sq : IsPullback j s q g) (e : Δ[1] ⟶ X) :
    IsCocartesianEdge s e ↔ IsCocartesianEdge q (e ≫ j) := by
  rw [IsCocartesianEdge, IsCocartesianEdge, opEdgeMap_comp]
  exact IsCartesianFibration.isCartesianEdge_iff_of_isPullback hq
    (opEquivalence.functor.map_isPullback sq) _

theorem local_pullback {j : X ⟶ Y} {s : X ⟶ T} {g : T ⟶ B}
    (hq : IsCocartesianFibration q) (sq : IsPullback j s q g) (e : Δ[1] ⟶ X) :
    LocalEdge s e ↔ LocalEdge q (e ≫ j) := by
  rw [localEdge_iff (isCocartesianFibration_of_isPullback sq hq), localEdge_iff hq,
    edge_pullback hq sq]

namespace MapOver

def ident (p : X ⟶ B) : MapOver p p :=
  ⟨𝟙 _, Category.id_comp _, fun e he => by rwa [Category.comp_id]⟩

def comp (f : MapOver p q) (g : MapOver q r) : MapOver p r :=
  ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.over, f.over], fun e he => by
    rw [← Category.assoc]
    exact g.preserves _ (f.preserves e he)⟩

theorem opposite_ident (hp : IsCocartesianFibration p) :
    (opposite hp hp).symm (ident p) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  exact opFunctor.map_id X

theorem opposite_comp (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hr : IsCocartesianFibration r) (f : MapOver p q) (g : MapOver q r) :
    (opposite hp hr).symm (comp f g) =
      (opposite hp hq).symm f ≫ (opposite hq hr).symm g := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  exact opFunctor.map_comp f.hom g.hom

def restrict (f : MapOver p q) (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) (g : T ⟶ B) :
    MapOver (pullback.snd p g) (pullback.snd q g) where
  hom := baseChangeMap f.over g
  over := baseChangeMap_snd _ _
  preserves e he := by
    rw [edge_pullback hq (IsPullback.of_hasPullback q g), Category.assoc,
      baseChangeMap_fst, ← Category.assoc]
    exact f.preserves _ ((edge_pullback hp (IsPullback.of_hasPullback p g) _).mp he)

theorem restrict_ident (hp : IsCocartesianFibration p) (g : T ⟶ B) :
    (ident p).restrict hp hp g = ident (pullback.snd p g) := by
  apply MapOver.ext
  apply pullback.hom_ext <;> simp [restrict, ident, baseChangeMap_fst, baseChangeMap_snd]

theorem restrict_comp (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hr : IsCocartesianFibration r) (f : MapOver p q) (d : MapOver q r) (g : T ⟶ B) :
    (f.comp d).restrict hp hr g = (f.restrict hp hq g).comp (d.restrict hq hr g) := by
  apply MapOver.ext
  apply pullback.hom_ext <;> simp [restrict, comp, baseChangeMap_fst, baseChangeMap_snd]

theorem restrict_twice (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (f : MapOver p q) (g : T ⟶ B) (v : U ⟶ T) :
    ((f.restrict hp hq g).restrict
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p g) hp)
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q g) hq) v).hom ≫
      (pullbackLeftPullbackSndIso q g v).hom =
      (pullbackLeftPullbackSndIso p g v).hom ≫ (f.restrict hp hq (v ≫ g)).hom :=
  baseChangeMap_comp_pullbackLeftPullbackSndIso f.over g v

end MapOver
end RSTT.Grothendieck.HornLifts
