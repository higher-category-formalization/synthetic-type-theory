import TriangulatedModel.FiberSplit
import TriangulatedModel.Univalence

/-! # The identity function with a specified contraction of each fiber -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Ua
open Universe

theorem idAction : IsIso (Maps.atCode Maps.name.{u}) := by
  let D := Maps.idData.{u}
  have s : IsPullback (Maps.arg D.code) (Maps.dom D.code) generic D.x := by
    rw [← D.code_src]; exact Maps.source_sq _
  have t : IsPullback (Maps.img D.code) (Maps.cod D.code) generic D.y := by
    rw [← D.code_tgt]; exact Maps.target_sq _
  let e := Maps.same D.square s
  let g := Maps.same D.square t
  have w : e.hom ≫ Maps.atCode D.code = g.hom := by
    apply t.hom_ext
    · rw [Category.assoc,Maps.same_tag]
      exact (Maps.atCode_result D.code (Maps.same_base D.square s) (Maps.same_tag D.square s)
        (D.valid D.code D.code_ends)).trans D.beta
    · rw [Category.assoc,Maps.atCode_over,Maps.same_base,Maps.same_base]
  exact IsIso.of_isIso_fac_left w

local instance src_fib : Fibration (Over.mk Maps.srcDisplay.{u}).hom := Maps.first_fib _
local instance tgt_fib : Fibration (Over.mk Maps.tgtDisplay.{u}).hom := Maps.first_fib _
local instance iso : IsIso (IsoFibers.applied Maps.opMap Maps.name.{u}) := idAction

def identityProof : U.{u} ⟶ Equivalences.object :=
  IsoFibers.proof Maps.opMap Maps.name

theorem identity_map : identityProof.{u} ≫ Equivalences.witness = Maps.name :=
  IsoFibers.proof_over _ _

theorem identity_over : identityProof.{u} ≫ Equivalences.display = prod.lift (𝟙 _) (𝟙 _) := by
  rw [Equivalences.display,← Category.assoc,identity_map,Maps.name_ends]

end Ua
end RSTT.Triangulated.Context
