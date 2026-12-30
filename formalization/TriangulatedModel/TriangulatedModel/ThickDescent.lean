import TriangulatedModel.ThickFactor

/-! Exact simplex detection for sieves on represented contexts.
The descent statements allow arbitrary further substitutions. -/

open CategoryTheory Opposite TinyInterval.Derived MonoidalClosed
open HomotopicalAlgebra HigherToposTheory
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen
namespace RSTT.IntervalSite
noncomputable section
universe u
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {P : Object} {X Z E B : Spaces.{u}}

namespace Test
variable (w : Test P)

def OnSimplices := ∀ {d : SimplexCategory} (p : chain.obj d ⟶ P), w.holds p

theorem covered_iff : w.Covered ↔ w.OnSimplices := by
  constructor
  · intro h d p
    exact h p (sorted_comp (d := d) (𝟙 _) p)
  · intro h Q p hp
    obtain ⟨n,a,b,rfl⟩ := factors p hp
    exact w.pull a b (h b)

theorem descent (h : w.OnSimplices) (a : X ⟶ represented P) (r : Cover.Rule.{u}) :
    r.holds (w.inclusion a) :=
  w.applies a (w.covered_iff.mpr h) r

theorem descent_weak (h : w.OnSimplices) (a : X ⟶ represented P) (z : ComparisonLocal Z) :
    WeakEquivalence ((pre (w.inclusion a)).app Z) :=
  w.descent h a (Cover.weak z)

theorem descent_sections (h : w.OnSimplices) (a : X ⟶ represented P)
    {p : E ⟶ B} (z : Sections.Local p) :
    Sections.Stable p (w.inclusion a) :=
  w.descent h a (Sections.relative z)

theorem detects (h : IsIso (onChains.map (w.inclusion (𝟙 (represented.{u} P))))) :
    w.OnSimplices := by
  intro d p
  let f := onChains.map (w.inclusion (𝟙 (represented.{u} P)))
  have hi : IsIso ((f.app (op d)).app (op ⦋0⦌)) := inferInstance
  obtain ⟨y,e⟩ := ((isIso_iff_bijective _).mp hi).surjective (ULift.up.{u} p)
  have e' : y.val.down = p := congrArg ULift.down e
  exact e' ▸ y.2

theorem strict_iff : w.OnSimplices ↔ ∀ Z : Spaces.{u}, Local Z →
    Cover.Inverts (w.inclusion (𝟙 (represented P))) Z :=
  ⟨fun h _ z => w.descent h _ (Cover.strict z),fun h => w.detects (stable _ h)⟩

theorem iso_iff : w.OnSimplices ↔ IsIso (onChains.map (w.inclusion (𝟙 (represented.{u} P)))) :=
  ⟨fun h => stable _ (w.strict_iff.mp h),w.detects⟩

end Test
end
end RSTT.IntervalSite
