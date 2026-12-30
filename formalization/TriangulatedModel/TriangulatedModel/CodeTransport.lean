import TriangulatedModel.CodeTerms

/-!
# Moving open terms through a small presentation

The two transports use the actual classifier square. Their
composites on elements are identities. Both directions commute
with changing the context of the term.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory



namespace Context.Family
variable {Γ Δ : Cubes.{u+1}} (A : Family Γ) (h : A.d.Bounded)

theorem unquote_quote (s : A.Value) : A.unquoteTerm h (A.quoteTerm h s) = s :=
  (A.quoteEquiv h).left_inv _

theorem quote_unquote (s : (decode (A.classify h)).Value) :
    A.quoteTerm h (A.unquoteTerm h s) = s :=
  (A.quoteEquiv h).right_inv _

def decodeChange (s : (decode (A.classify h)).Value) (k : Δ ⟶ Γ) :
    (decode ((A.pull k).classify h)).Value :=
  ⟨k ≫ s.val,by
    change (_ ≫ _) ≫ (decode (A.classify h)).d.p = _
    rw [Category.assoc,s.2,classify_pull]
    rfl⟩

theorem unquoteTerm_pull (s : (decode (A.classify h)).Value) (k : Δ ⟶ Γ) :
    (A.pull k).unquoteTerm h (A.decodeChange h s k) = substitute (A.unquoteTerm h s) k := by
  apply ((A.pull k).quoteEquiv h).injective
  change (A.pull k).quoteTerm h _ = (A.pull k).quoteTerm h _
  rw [quote_unquote]
  apply Subtype.ext
  rw [quoteTerm_pull,quote_unquote]
  rfl

theorem quote_square (s : A.Value) :
    A.graph s ≫ (A.comparison h).hom = (decode (A.classify h)).graph (A.quoteTerm h s) := by
  apply (decode (A.classify h)).square.hom_ext
  · rw [Category.assoc,A.comparison_coord,A.graph_coord_assoc,Family.graph_coord];rfl
  · rw [Category.assoc,A.comparison_projection,A.graph_projection,Family.graph_projection]

end Context.Family
end RSTT.Triangulated
