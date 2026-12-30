import HornLifts.Action
import Straightening.Large

/-! # Comparing dependent horn families with the Grothendieck construction

A family is an inner fibration with coherent local lifts. The comparison
with a pullback of the universal family uses the covariant map on
total spaces and preservation of sections in every context. The return
map and both marked homotopies are then constructed in the opposite
slice. Smallness is required on fibers when working in the universe
of the classifier.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open RSTT.Grothendieck.Dual
set_option backward.isDefEq.respectTransparency false

section Objects

variable {B X Y T : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

/-- The horn presentation, with the space of witnesses left unpointed. -/
structure Family (B : SSet.{u}) where
  total : SSet.{u}
  projection : total ⟶ B
  inner : InnerFibration projection
  lifts : Nonempty (Coherent projection)

theorem Family.cocartesian (a : Family B) : IsCocartesianFibration a.projection := by
  have := a.inner
  exact coherent_iff.mp a.lifts

def Family.ofCocartesian (p : X ⟶ B) (hp : IsCocartesianFibration p) : Family B := by
  have := (criterion.mp hp).1
  exact ⟨X, p, this, coherent_iff.mpr hp⟩

def Family.restrict (a : Family B) (g : T ⟶ B) : Family T :=
  ofCocartesian _ (isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback a.projection g) a.cocartesian)

theorem Family.represented (v : (cocartNerve B) _⦋0⦌) :
    ∃ a : Family B, Nonempty (marked (vertex a.projection a.cocartesian) ≅ marked v) := by
  obtain ⟨X, p, hp, h⟩ := HornLifts.represented v
  exact ⟨ofCocartesian p hp, h⟩

theorem MapOver.marked_iff (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (f : MapOver p q) :
    MarkedSSet.IsCartesianEquivalence ((opposite hp hq).symm f) ↔
      SimplicialMap.IsCategoricalEquivalence f.hom := by
  have w : opFunctor.map f.hom ≫ opFunctor.map q = opFunctor.map p :=
    (opFunctor.map_comp _ _).symm.trans (congrArg opFunctor.map f.over)
  have h := (cartesianFibrationEquivalence_tfae
    (p := opFunctor.map p) (q := opFunctor.map q) hp hq (opFunctor.map f.hom)
    w f.op_preserves).out 3 1
  refine h.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff _).mp
      h.categoricalEquivalences)
  · exact .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff _).mpr
      h.categoricalEquivalences)

end Objects

open Diagram (code grothendieck isCocartesian)
open Straightening (Comparison)

variable {B X T : SSet.{u+1}} {p : X ⟶ B} {F G : B ⟶ catInfinity.{u}}

/-- The comparison starts with the actual universal pullback. -/
def familyOf (F : B ⟶ catInfinity.{u}) : Family B :=
  Family.ofCocartesian (grothendieck F) (isCocartesian F)

theorem familyOf_universal (F : B ⟶ catInfinity.{u}) :
    IsPullback (Construction.comparison (code F))
      (opFunctor.map (familyOf F).projection) Construction.universal (code F) :=
  Construction.square (code F)

/-- Compare a projection with the Grothendieck family of F by a map
over the base carrying dependent sections to dependent sections. -/
structure Presents (p : X ⟶ B) (F : B ⟶ catInfinity.{u}) where
  hom : X ⟶ (familyOf F).total
  over : hom ≫ (familyOf F).projection = p
  equivalence : SimplicialMap.IsCategoricalEquivalence hom
  carries : ∀ {T : SSet.{u+1}} (r : Request (opFunctor.map p) T) (s : Section r),
    ∃ t : Section (pushRequest over r), t.hom = s.hom ≫ opFunctor.map hom

def present (c : Comparison p F) : Presents p F where
  hom := c.totalMap
  over := c.over
  equivalence := c.categorical
  carries := (preserves_iff c.fib (isCocartesian F) c.over).mp c.cocartesian

namespace Presents

variable (d : Presents p F)

def map (hp : IsCocartesianFibration p) : MapOver p (familyOf F).projection :=
  ⟨d.hom, d.over, (preserves_iff hp (familyOf F).cocartesian d.over).mpr d.carries⟩

/-- Obtain a marked homotopy inverse without choosing it in the
definition of a presentation. The forward map is preserved strictly. -/
theorem realize (hp : IsCocartesianFibration p) :
    ∃ c : Comparison p F, c.totalMap = d.hom := by
  let f := d.map hp
  let w := (opposite hp (isCocartesian F)).symm f
  have hw : MarkedSSet.IsCartesianEquivalence w :=
    (MapOver.marked_iff hp (isCocartesian F) f).mpr d.equivalence
  obtain ⟨r, h, k⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence
    (p := opFunctor.map p) hp (Construction.cartesian (code F)) hw
  let c : Comparison p F := ⟨hp, w, r, h, k⟩
  refine ⟨c, ?_⟩
  apply opEquivalence.functor.map_injective
  exact c.op_totalMap

theorem restrict_equivalence (hp : IsCocartesianFibration p) (g : T ⟶ B) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap d.over g) := by
  obtain ⟨c, h⟩ := d.realize hp
  have w : baseChangeMap c.over g = baseChangeMap d.over g := by
    apply pullback.hom_ext
    · simp only [baseChangeMap_fst, h]
      exact (baseChangeMap_fst d.over g).symm
    · simp only [baseChangeMap_snd]
      exact (baseChangeMap_snd d.over g).symm
  rw [← w]
  exact c.restrict_categorical g

include d in
theorem baseChange (hp : IsCocartesianFibration p) (g : T ⟶ B) :
    Nonempty (Presents (pullback.snd p g) (g ≫ F)) := by
  obtain ⟨c, _⟩ := d.realize hp
  exact (c.baseChange (IsPullback.of_hasPullback p g)).map present

end Presents

theorem presentation_iff (hp : IsCocartesianFibration p) :
    Nonempty (Presents p F) ↔ Nonempty (Comparison p F) :=
  ⟨fun ⟨d⟩ => ⟨(d.realize hp).choose⟩, Nonempty.map present⟩

theorem large_iff (a : Family B) :
    (∃ F : B ⟶ catInfinity.{u}, Nonempty (Presents a.projection F)) ↔
      ∀ s : (Δ[0] : SSet.{u+1}) ⟶ B,
        IsEssentiallySmallQuasicategory.{u} (pullback a.projection s) :=
  (exists_congr (fun _ => presentation_iff a.cocartesian)).trans
    (Straightening.exists_comparison_iff a.cocartesian)

theorem recover_iff :
    Nonempty (Presents (familyOf F).projection G) ↔ AreHomotopic F G :=
  (presentation_iff (familyOf F).cocartesian).trans Straightening.grothendieck_iff

section Small

variable {S : SSet.{u}} (a : Family S)

def classify := Straightening.straighten a.projection a.cocartesian

def classified : Presents (Straightening.lift.map a.projection) (classify a) :=
  present (Straightening.compare a.projection a.cocartesian)

theorem unique (G : Straightening.lift.obj S ⟶ catInfinity.{u}) :
    AreHomotopic (classify a) G ↔ Nonempty (Presents (Straightening.lift.map a.projection) G) :=
  (Straightening.homotopic_iff a.cocartesian G).trans
    (presentation_iff (Straightening.compare a.projection a.cocartesian).fib).symm

end Small
end RSTT.Grothendieck.HornLifts
