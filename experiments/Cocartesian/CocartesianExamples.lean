import Cocartesian.Uniform

/-! Independent uses of the integrated geometric comparison. -/

open CategoryTheory SSet HigherToposTheory
open RSTT.Grothendieck
open scoped Simplicial

universe u

example {S X : SSet.{u}} {p : X ⟶ S} (hp : Pointwise p) (hc : Closed p) :
    IsCocartesianFibration p :=
  hp.iff_closed.mpr hc

example {S X : SSet.{u}} {p : X ⟶ S} [InnerFibration p]
    (h : Coherent p) (e : Δ[1] ⟶ X) (he : Local p e) : IsCocartesianEdge p e :=
  h.global he

example {S X : SSet.{u}} {p : X ⟶ S} :
    IsCocartesianFibration p ↔ InnerFibration p ∧ Coherent p :=
  criterion

open RSTT.Grothendieck.Construction

example {B : SSet.{u+1}} (b : Code B) :
    IsCartesianClassifiedBy (opFunctor.map (projection b)) b ∧
      Coherent (projection b) :=
  ⟨classified b, coherent b⟩

example {B : SSet.{u+1}} (b : Code B) (e : Δ[1] ⟶ B.op) :
    ∃ g, (IntervalCorrespondence.ofEdge (dual b) e).IsAssociatedRight g :=
  exists_action b e

example {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    MarkedSSet.IsCartesianEquivalence (fromRelative F hF) :=
  fromRelative_equivalence F hF

example {S X : SSet.{u}} {p : X ⟶ S} [InnerFibration p] (hp : IsCocartesianFibration p) :
    Nonempty (Dual.Cleavage (opFunctor.map p)) :=
  uniform_iff.mpr hp

example {S X : SSet.{u}} {p : X ⟶ S} [InnerFibration p]
    (c : Dual.Cleavage (opFunctor.map p)) :
    IsCocartesianFibration p :=
  uniform_iff.mp ⟨c⟩
