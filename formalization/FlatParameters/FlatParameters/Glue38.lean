import FlatParameters.Glue38Restore
import FlatParameters.Glue38Eta
import FlatParameters.Diagram38Same

/-! The target in Lemma 36 is independent of the chosen coherent lifts. It depends on the cylinder diagram through its endpoints and its arrow. -/
namespace RSTT.FlatParameters.Derivation
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
set_option maxRecDepth 33000
set_option maxHeartbeats 4200000
set_option pp.maxSteps 1000
namespace Glue36.Applied
variable {Γ : Env} {x a a' w w' r v e u : Expr}

theorem sameTarget (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (ha' : Judges Γ a' ((Product x).fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk (Product x) a))
    (hv : Judges Γ v (Triangle.inner (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hw' : Judges Γ w' (Categories.coherent (Product x) a'))
    (he : Judges Γ e (.two .ident a a')) :
    ∃ p, Judges Γ p (.two .ident (B (args x a w)) (B (args x a' w'))) := by
  obtain ⟨_,h⟩ := Diagram38.sameDecode hx ha ha' hr hv hw hw' he
  exact ⟨_,Diagram38.sameFromPath hx ha ha' hw hw' h⟩

theorem independent (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hw' : Judges Γ w' (Categories.coherent (Product x) a)) :
    ∃ p, Judges Γ p (.two .ident (B (args x a w)) (B (args x a w'))) := by
  have t := Categories.tailTyped hu
  have i := Triangle.promoteTyped (productTyped hx) ha (Categories.tailTyped t).fst
  exact sameTarget hx ha ha t.fst i hw hw' (.refl ha)
end Glue36.Applied

namespace Diagram38
variable {Γ : Env} {x r : Expr}

theorem sub_eta (s : Sub) (x r : Expr) : sub s (eta x r) = eta (sub s x) (sub s r) := by
  simp only [eta,evaluate,sub,constSub _ (Expansion.typed .empty)]

theorem expandedTyped (hx : Judges Γ x (.univ 1)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (expanded x r) (x.fn arrowType) :=
  RTyped hx (sourceTyped hx hr) (destTyped hx hr) (arrowTyped hx hr)

theorem rebuildExpanded (hx : Judges Γ x (.univ 1)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (rebuildPath x (eta x r)) (.two .ident (rebuild x (expanded x r)) (rebuild x r)) :=
  sameRebuild hx (expandedTyped hx hr) hr (etaTyped hx hr)
end Diagram38

end RSTT.FlatParameters.Derivation
