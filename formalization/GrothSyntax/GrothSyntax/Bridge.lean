import GrothSyntax.Endpoints
import SpaceBridge.Action

/-!
Compare the internal transport term over the universal family with both
the geometric A.29 choice and the HCFP pointed evaluation. Keep the
induced map and its source point fixed throughout.
-/
open CategoryTheory Limits Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory
open scoped Simplicial

namespace RSTT.Simplicial.Split.Groth.Bridge
open Transfer Transfer.Double Families Families.Covariant Transfer.Geometric
open DirectedUniverse SpaceBridge SpaceBridge.Transport External Open
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

variable {K : SSet.{u+1}} {a : K ⊗ Δ[1] ⟶ codes.{u}} {x : K ⟶ elements.{u}}
  (p : Probe a x)

def point : Sec pointed (Action.start.comp p.arr) :=
  ⟨(Inverse.decode _).tag.comp p.pt,congrArg (Action.start.comp p.arr).comp p.lies⟩

abbrev scene := env universeInput generic_left p.arr (point p)

theorem legalArgs : Legal (@universeInput.model.table) args (scene p) :=
  legal universeInput generic_left _ _

/-- The lift witness retains the graph judgment at the literal action term. -/
structure Reading (p : Probe a x) where
  lift : Double.Hom (Double.prod (context K) intervalObject) universeInput.{u}.E
  over : pointed.comp lift = Double.uncurry p.arr
  starts : lift.comp (pinAt _ 0) = (point p).map
  eval : Eval (@universeInput.model.table) (scene p) out
    (Tagged.Elem.mk (universeInput.atMap (Action.finish.comp p.arr)).tag (lift.comp (pinAt _ 1)))

theorem existsReading : Nonempty (Reading p) := by
  obtain ⟨l,f,g,r⟩ := Groth.transport universeInput generic_left p.arr (point p)
  exact ⟨l,f,g,r⟩

namespace Reading
variable {p} (t : Reading p)

abbrev value := row (t.lift.comp (pinAt _ 1))

theorem source : SSet.ι₀ ≫ prism t.lift = x :=
  (congrArg row t.starts).trans p.input

theorem projection : prism t.lift ≫ family = a :=
  (congrArg prism t.over).trans p.base

theorem base :
    Action.arrowsToInputs.comp (Double.curry t.lift) = (Inverse.input p.arr).comp p.pt := by
  have r : (postAt intervalObject pointed).comp (Double.curry t.lift) = p.arr :=
    (congrArg Double.curry t.over).trans (Double.curry_uncurry p.arr)
  apply Double.Hom.ext
  intro m n z
  exact Subtype.ext (Prod.ext
    (Double.Hom.at (r.trans (congrArg p.arr.comp p.lies).symm) z)
    (Double.Hom.at ((at_curry _ 0).trans t.starts) z))

/-- Vertical homotopy of the *lifts* rel common base and initial point.
No uniqueness of a chosen section by definitional equality is used. -/
theorem vertical :
    ∃ k : Double.Hom (context K) Action.P.H,
      Action.P.source.comp k = Action.chosen.comp ((Inverse.input p.arr).comp p.pt) ∧
      Action.P.target.comp k = Double.curry t.lift := by
  obtain ⟨k,i,j⟩ := Action.any_lift (Double.curry t.lift)
  exact ⟨k,i.trans (congrArg Action.chosen.comp t.base),j⟩

end Reading

section
variable {c d : codes.{u} _⦋0⦌} (w : K ⟶ HigherToposTheory.rightMappingSpace c d)
  (x : K ⟶ elements.{u}) (hx : x ≫ family = SSet.const c)

include hx in
/-- One overcategory input suffices for both comparisons. Both homotopies
are in the *same fiber* over the decoded target. -/
theorem comparison (p : Probe (runArrow w) x) (t : Reading p) :
    ∃ (b : K ⟶ pointOvercategoryTotal pointedSpacesProjection (decodeSpaces.app _ d)),
      b ≫ pullback.fst _ _ = rightPart (induced w) ∧ initialPoint b = x ≫ decodePoints ∧
      ∀ y ∈ ({p.act, t.value} : Set (K ⟶ elements.{u})), ∃ e,
        e ≫ pullback.snd (SSet.const (decodeSpaces.app _ d) : Δ[0] ⟶ _) pointedSpacesProjection =
          y ≫ decodePoints ∧ Nonempty (SSet.Homotopy (b ≫ pointedMappingYonedaAdjoint _) e) := by
  obtain ⟨b,e,r,a,h,a'⟩ := inducedEvaluation w x hx p
  refine ⟨b,e,r,?_⟩
  rintro y (rfl|hy)
  · exact ⟨a,h,a'⟩
  obtain rfl : y = t.value := hy
  have k : runArrow w ≫ decodeSpaces = cone b := by
    have g : rightPart (induced w) = w ≫ rightPart
        (HigherToposTheory.rightMappingSpaceMap decodeSpaces c d) := Category.assoc _ _ _
    rw [cone,e,g,comp_whiskerRight]
    simp only [runArrow,Category.assoc,prism_map]
  let f : PointOvercategoryPrismLift b := {
    arrow := prism t.lift ≫ decodePoints
    over := by rw [Category.assoc,decode_over,← Category.assoc,t.projection]; exact k
    source := by rw [← Category.assoc,t.source]; exact r.symm }
  exact ⟨f.endpoint,f.endpoint_snd.trans (Category.assoc _ _ _).symm,
    pointedMappingYonedaAdjoint_homotopic_transport f⟩

include hx in
theorem realizes : ∃ p : Probe (runArrow w) x, Nonempty (Reading p) :=
  ⟨(runs w x hx).some,existsReading _⟩

end
end
end RSTT.Simplicial.Split.Groth.Bridge
