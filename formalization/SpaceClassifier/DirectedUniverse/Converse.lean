import DirectedUniverse.Obstruction

/-!
# The external converse and its parameter restriction

A reindexed left code always gives a left fibration on the whole parameter
object. Testing only arrows that fix some parameters can lose information.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric
universe u v
set_option backward.isDefEq.respectTransparency false

variable {W : Double.{v}}

/-- Keep the whole existing name, even for a base larger than the fibers. -/
theorem classified_name (a : Hom W Codes.U.{u}) :
    tests.Pass (Sec.drop Codes.d a) ↔
      ∃! b : Hom W Spaces.{u}, embed.comp b = a := by
  let e := Maps.join generic horns.inclusion a
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (factors a).mp fun j => (e.lifts _).mp (h j)
    exact ⟨b,hb,fun z hz => cancel (hz.trans hb.symm)⟩
  · rintro ⟨b,hb,_⟩ j
    exact (e.lifts _).mpr ((factors a).mpr ⟨b,hb⟩ j)

/-- The converse is for a whole external parameter object. -/
theorem covariance_name {X : Double.{u+1}} (h : IsReedyFibrant (obj X)) (a : Codes.Code X) :
    Nonempty (Parameter.Covariance.predicate h
      (pull_fibration Codes.d a genericReedy)).Value ↔
        ∃! b : Hom X Spaces.{u}, embed.comp b = a :=
  (Parameter.Covariance.left h _).trans ((test_iff _).symm.trans (classified_name a))

namespace Obstruction

/-- At every fixed parameter in every context, even a strict unique
extension exists. The ambient parameter is held constant along the line. -/
theorem fixed (t : Hom W intervalObject) (x : Sec p t) :
    ∃! y : Sec p (t.comp (fst W intervalObject)), y.pull (pinAt W 0) = x :=
  ⟨x.pull (fst W intervalObject),rfl,fun _ _ => Sec.ext (Hom.ext fun _ => rfl)⟩

theorem varying : ¬ tests.Pass (Sec.drop Codes.d code) := by
  intro h
  obtain ⟨b,hb,_⟩ := (classified_name code).mp h
  exact no_arrow ⟨b,hb⟩

end Obstruction
end RSTT.Simplicial.DirectedUniverse
