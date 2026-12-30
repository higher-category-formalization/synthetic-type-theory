import TriangulatedModel.Functions

/-! # Evaluation at a specified argument on the context of all sections -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Family
variable {X : Cubes.{u}} (D : Family X) (A : Family D.total) (s : D.Value)

def plugAt : (D.pi A).total ⟶ D.graphSpace A :=
  pullback.lift (D.pi A).coord ((D.pi A).projection ≫ D.graph s ≫ D.input A) (by
    rw [Category.assoc,Category.assoc,Family.input_fst,Family.graph_projection_assoc]
    exact (D.pi A).square.w)

@[reassoc] theorem plugAt_fst :
    D.plugAt A s ≫ pullback.fst _ _ = (D.pi A).coord := pullback.lift_fst _ _ _

@[reassoc] theorem plugAt_snd :
    D.plugAt A s ≫ pullback.snd _ _ = (D.pi A).projection ≫ D.graph s ≫ D.input A :=
  pullback.lift_snd _ _ _

def evaluateAt : (D.pi A).total ⟶ A.d.E :=
  D.plugAt A s ≫ D.evaluate A ≫ Display.result D.d A.d

@[reassoc] theorem evaluateAt_over :
    D.evaluateAt A s ≫ A.d.p = (D.pi A).projection ≫ D.graph s ≫ A.name := by
  have h : Display.result D.d A.d ≫ A.d.p = Display.output D.d A.d ≫ Display.read D.d A.d :=
    pullback.condition.symm
  rw [evaluateAt,Category.assoc,Category.assoc,h,evaluate,Products.ev_over_assoc]
  erw [plugAt_snd_assoc,input_read]

theorem plugAt_graph (f : (D.pi A).Value) :
    (D.pi A).graph f ≫ D.plugAt A s = D.graph s ≫ D.plug A f := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,plugAt_fst,plug_fst,graph_coord,graph_projection_assoc]
  · rw [Category.assoc,Category.assoc,plugAt_snd,plug_snd,graph_projection_assoc]

@[reassoc] theorem evaluateAt_graph (f : (D.pi A).Value) :
    (D.pi A).graph f ≫ D.evaluateAt A s = (D.app A f s).val := by
  rw [evaluateAt,← Category.assoc,plugAt_graph,Category.assoc]
  rfl

end Family
end RSTT.Triangulated.Context
