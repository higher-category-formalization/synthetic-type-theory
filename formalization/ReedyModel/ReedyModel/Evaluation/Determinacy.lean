import ReedyModel.Evaluation.Existence

/-!
# A determinacy criterion for the least equality-closed relation

The forward implication in the criterion constructs the graph by
induction on actual derivations. In the converse the realization of
a given graph supplies preservation. The latter is never used in
constructing the witness in the forward direction.

Functionality is a mathematical obligation. Including syntactic
equality and mixed substitution in a closure system does not prove
that they preserve the intended semantic values.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Classifying Transfer Transfer.Double
noncomputable section
universe u

abbrev Saturated : Evaluation.{u} := Hull Preserves

theorem Graph.preserves {R : Evaluation.{u}} (h : Graph R)
    (o : Graph.Operations R) : Preserves R := by
  intro n m B Γ X e a b A T s v j d r
  exact h.changeTerm v ((h.equations o).terms j) j.regular.out.2.1 j.regular.out.2.2 d r

namespace Saturated

theorem closed : Closed Saturated.{u} := Hull.closed

theorem preserve : Preserves Saturated.{u} := by
  intro n m B Γ X e a b A T s l j d r S h k
  have z : Below Saturated S := Hull.least (P := Preserves) h @k
  exact k (fun i => (l i).mono z) j (d.mono z) (z r)

theorem consistent (p : Functional Saturated.{u}) : Consistent Saturated.{u} :=
  ⟨closed,p,preserve⟩

theorem total (p : Functional Saturated.{u}) : Total Saturated.{u} :=
  (consistent p).total

theorem instanceOf (p : Functional Saturated.{u}) : Graph Saturated.{u} :=
  (consistent p).graph

theorem criterion : Functional Saturated.{u} ↔
    ∃ R : Evaluation.{u}, Closed R ∧ Graph R := by
  constructor
  · exact fun p => ⟨_,closed,instanceOf p⟩
  · rintro ⟨R,c,g⟩
    exact Hull.functional (P := Preserves) c (by exact g.preserves c.toOperations) g.unique

variable (p : Functional Saturated.{u})

def realization : Realization (Classifying.model theory.bare) Split.model.{u} :=
  (instanceOf p).realization closed.toOperations

theorem recover {Γ : Context theory.bare} (x : Classifying.Value Γ) :
    (Classifying.interpret (((instanceOf p).equations closed.toOperations).laws.functor.classifier
      (X := Γ) (Quotient.mk _ x.code)) x.ok).val = (instanceOf p).reader.termAt x :=
  (instanceOf p).recover closed.toOperations x

end Saturated
end
end RSTT.Simplicial.Split.Geometry
