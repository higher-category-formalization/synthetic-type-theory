import RezkGeometry.Comparison
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

open Internal

theorem internal {A : Ty sig 0 0} (t : IsType B .nil A) :
    Valid h (rezk A) ↔ Valid h (isSegal A) ∧ Valid h (Fillers.criterion A) := by
  let v := segalForm t
  let c := criterionForm t
  let r := rezkForm t
  constructor
  · intro z
    let a := Assumptions.snoc Assumptions.nil r z
    have b := r.newest
    rw [rezk_sub] at b
    refine ⟨a.close v ?_,a.close c ?_⟩
    · change Witness _ _ ((isSegal A).sub TSub.shift)
      rw [isSegal_sub]
      exact (Derivation.fst b).witness
    · change Witness _ _ ((Fillers.criterion A).sub TSub.shift)
      rw [criterion_sub]
      exact forgetRezk b.witness
  · rintro ⟨p,q⟩
    refine External.Real.two r v c p q ?_
    let u := c.wk v
    have b := v.newest.wk u
    let C := ((Ctx.nil.snoc (isSegal A)).snoc ((Fillers.criterion A).sub TSub.shift))
    have j : HasType B C
        (.var 0) (((Fillers.criterion A).sub TSub.shift).sub TSub.shift) := u.newest
    simp only [Judgment.sub,isSegal_sub] at b
    simp only [criterion_sub] at j
    simp only [rezk_sub]
    exact makeRezk ((t.wk v).wk u) b.witness j.witness

theorem css : Valid h (rezk Free.X) ↔ IsCompleteSegalSpaceSpec (obj X) := by
  rw [internal h baseForm,segal h]
  exact and_congr_right fun s => completeness h s

theorem rezk_iff :
    Nonempty (interpretation h (rezkForm baseForm)).Value ↔ IsCompleteSegalSpaceSpec (obj X) :=
  (valid_iff h _).symm.trans (css h)

end
end RSTT.Simplicial.Split.Classified
