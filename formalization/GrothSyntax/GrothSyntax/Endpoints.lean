import GrothSyntax.Action
import ArrowColumns.Presentation
import DirectedUniverse.Action

/-! Transfer of the open action to the horizontal interval of RS (A.29). -/
namespace RSTT.Simplicial.Split.Groth
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal External
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open Transfer.Geometric Families.Covariant
abbrev axis : Double.Equiv intervalObject Lower.L := liftIso (Simplex.iso 1)
variable (I : Input.{u}) (h : IsReedyLeftFibration (map I.p)) {W : Double.{u}}
  (s : Hom W (Double.power intervalObject I.X))
  (p : Sec I.p ((atEnd I.X 0).comp s))

def read := curry ((uncurry s).comp (Families.base W axis.inv))

theorem readOver :
    (uncurry (read I s)).comp (Families.base W axis.hom) = uncurry s := by
  unfold read
  rw [uncurry_curry]
  exact Hom.ext fun z => congrArg (fun t => (uncurry s).app (z.1,t)) (axis.left z.2)

theorem readSource :
    (Lower.source I.X).comp (read I s) = (atEnd I.X 0).comp s := by
  apply Hom.ext
  intro m n z
  refine Eq.trans ?_ (Hom.at (readOver I s) (z, constAt 0))
  apply congrArg ((read I s).app z).app
  refine Prod.ext rfl ?_
  exact ((axis.right (initialFace.app (Start.pt m))).symm.trans
    (congrArg axis.hom.app (Start.initial (n := n) (Start.pt m))))

def readPointAt : Sec I.p ((Lower.source I.X).comp (read I s)) :=
  ⟨p.map,p.lies.trans (readSource I s).symm⟩

abbrev env := argsEnv I h (read I s) (readPointAt I s p)

theorem axisZero :
    (Families.base W axis.hom).comp (pinAt W 0) =
      lineZero I h (read I s) (readPointAt I s p) :=
  Hom.ext fun {m n} _ => Prod.ext rfl (ArrowColumns.start m n)

theorem axisOne :
    (Families.base W axis.hom).comp (pinAt W 1) =
      lineOne I h (read I s) (readPointAt I s p) :=
  Hom.ext fun {m n} _ => Prod.ext rfl (ArrowColumns.finish m n)

/-- The actual interpretation of the derived action selects a lift over s.
The resulting section is a point of the target fiber. -/
theorem transport :
    ∃ v : Hom (prod W intervalObject) I.E,
      I.p.comp v = uncurry s ∧ v.comp (pinAt W 0) = p.map ∧
      Eval (@I.model.table) (env I h s p) out
        (Tagged.Elem.mk (I.atMap ((atEnd I.X 1).comp s)).tag (v.comp (pinAt W 1))) := by
  obtain ⟨v,_,q,b⟩ := lifted I h (read I s) (readPointAt I s p)
  refine ⟨v.map.comp (Families.base W axis.hom),?_,?_,?_⟩
  · exact (congrArg (fun f => Hom.comp f (Families.base W axis.hom)) v.lies).trans (readOver I s)
  · exact (congrArg v.map.comp (axisZero I h s p)).trans q
  · change Eval _ _ _ (Tagged.Elem.mk (I.atMap ((atEnd I.X 1).comp s)).tag (v.map.comp ((Families.base W axis.hom).comp (pinAt W 1))))
    rw [axisOne I h s p]
    exact b

/-- The internal action is evaluated under a legal assignment,
including for arbitrary simplicial parameters. -/
theorem evalTyped : At (@I.model.table) (env I h s p)
    (.tm out (fiberAt argP (.eval pathVar RSTT.Simplicial.one))) :=
  (I.model.result output).2 (legal I h _ _)

end
end RSTT.Simplicial.Split.Groth
