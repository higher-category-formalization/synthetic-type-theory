import HornLifts

/-! # Using the image criterion on a path of arbitrary maps -/

open CategoryTheory SSet HigherToposTheory
open RSTT.Grothendieck.HornLifts
open RSTT.Grothendieck.Dual
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

universe u

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- It suffices to test the first map in a path. -/
example (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : Δ[1] ⟶ Higher.All hq p) (h : Higher.Preserves hq (stdSimplex.δ 1 ≫ f)) :
    ∃! g : Δ[1] ⟶ Higher.Maps hp hq, g ≫ Higher.forget hp hq = f :=
  (Higher.image_iff hp hq f).mpr
    ((Higher.restrict_iff hp hq anodyneExtensions_initialVertexStdSimplexOne f).mp h)

/-- Given a family of ordinary maps in the image of the enriched Hom,
recover the action at each vertex on dependent horn sections. -/
example (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    {K : SSet.{u}} (g : K ⟶ (MarkedSSet.sharpMapOver (naturalObject p hp).down.obj
      (naturalObject q hq).down.obj : SSet.{u}))
    (k : K _⦋0⦌) {T : SSet.{u}} (r : Request (opFunctor.map p) T) (s : Section r) :
    let f := g ≫ Higher.forget (p := opFunctor.map p) (q := opFunctor.map q) hp hq
    ∃ t : Section (pushRequest (Higher.over hq f k) r),
      t.hom = s.hom ≫ opFunctor.map (Higher.atVertex hq f k) := by
  let : Mono (Higher.forget (p := opFunctor.map p) (q := opFunctor.map q) hp hq) :=
    Higher.forget_mono _ _
  exact (Higher.sections_iff hp hq _).mp
    ⟨g, rfl, fun h w => (cancel_mono (Higher.forget (p := opFunctor.map p)
      (q := opFunctor.map q) hp hq)).mp w⟩ k r s
