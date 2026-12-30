import FlatParameters.Glue38

namespace RSTT.FlatParameters.RestorationExamples
open TT Derivation Diagram38
open RelativeGluing (Product)
open Glue36.Applied (args B)

variable {Γ : Env} {x d w p r : Expr}

-- Even a different choice on the decoded cylinder gives the same gluing family.
example (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x))
    (hw : Judges Γ w (Categories.coherent (Product x) (decoded x d))) :
    ∃ t, Judges Γ t (.two .ident (Reverse.glued x (.two .app (Diagram38.map x) d))
      (B (args x (decoded x d) w))) := by
  have ha := decodedTyped hx hd
  have u := testsTyped hx hd
  obtain ⟨t,h⟩ := Glue36.Applied.independent hx ha u (witnessTyped hx hd) hw
  have v := Reverse.gluedTyped hx ((Diagram38.mapTyped hx).applyFn hd)
  have s := Glue36.Applied.targetTyped (Glue36.Applied.assigned hx ha hw)
  exact ⟨t,h.conv (.ident ((RelativeGluing.productTyped hx).fn (.typeU 0)) v s)
    (.two (restoreAction x d).symm (.refl _))⟩

example (hx : Judges Γ x (.univ 1)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (rebuildPath x (Diagram38.eta x r))
      (.two .ident (rebuild x (Diagram38.R x (Diagram38.source x r) (Diagram38.dest x r) (Diagram38.arrow x r))) (rebuild x r)) :=
  rebuildExpanded hx hr
end RSTT.FlatParameters.RestorationExamples
