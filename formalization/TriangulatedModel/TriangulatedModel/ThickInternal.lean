import TriangulatedModel.ThickCharacterization

/-! The unrestricted detection theorem on internal homs and on
dependent section spaces between strictly local objects. -/

open CategoryTheory Opposite TinyInterval.Derived MonoidalClosed
open HomotopicalAlgebra HigherToposTheory
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen
namespace RSTT.IntervalSite
noncomputable section
universe u
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {X Y Z E B : Spaces.{u}} (m : Y ⟶ X)

theorem pre_local [IsIso (onChains.map m)] (h : Local Z) :
    IsIso ((pre m).app Z) := by
  have := local_unit_iso h
  have : IsIso ((pre m).app ((onChains ⋙ fromChains).obj Z)) := Cover.chain_cancellative m (onChains.obj Z)
  exact IsIso.of_isIso_fac_right (pre_comm_ihom_map m (includeChains.unit.app Z))

theorem local_comparison (h : Local Z) : ComparisonLocal Z := by
  intro U i j
  have := comparison_iso i j
  have := pre_local (incl i j) h
  infer_instance

theorem section_iso [IsIso (onChains.map m)] (p : E ⟶ B) (h : Local E) (k : Local B)
    {K : Spaces.{u}} (a : K ⟶ (ihom X).obj B) :
    IsIso (Sections.restrict p m a _ rfl) := by
  have := pre_local m h
  have := pre_local m k
  exact Sections.iso_of_pre _

theorem global_sections [IsIso (onChains.map m)] (p : E ⟶ B) (h : Local E) (k : Local B) :
    Sections.Stable p m := by
  intro K a b e
  subst b
  have := section_iso m p h k a
  infer_instance

end
end RSTT.IntervalSite
