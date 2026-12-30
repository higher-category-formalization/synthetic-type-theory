import FlatParameters.Glue38Rebuild
import FlatParameters.Diagram38Forward
import FlatParameters.Diagram38Glue

/-! The first projection of the forward diagram determines exactly the gluing family constructed from the original choices. -/
namespace RSTT.FlatParameters.Derivation
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
set_option maxRecDepth 33000
set_option maxHeartbeats 4200000
set_option pp.maxSteps 1000
namespace Diagram38
open Glue36.Applied (args B)
theorem rebuildCongr (x : Expr) {r r' : Expr} (h : Conv r r') :
    Conv (rebuild x r) (rebuild x r') := by
  have e := convFeed (.refl x) h (rebuild (.var 1) (.var 0))
  simp only [sub_rebuild,sub,feed1,feed0] at e
  exact e

theorem restoreAction (x d : Expr) :
    Conv (Reverse.glued x (.two .app (map x) d)) (B (args x (decoded x d) (witness x d))) :=
  .trans (rebuildCongr x (action x d)) (rebuildDecode x _ _)

theorem restoreRecord (x a u w n : Expr) :
    Conv (Reverse.glued x (fromFamily x a u w n)) (B (args x a w)) :=
  .trans (rebuildCongr x (show Conv _ (decode x a w) from .fst)) (rebuildDecode x a w)

variable {Γ : Env} {x a a' w w' r r' p : Expr}
theorem sameFromRecord (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hr : Judges Γ r (x.fn arrowType))
    (he : Judges Γ p (.two .ident (decode x a w) r)) :
    Judges Γ (rebuildPath x p) (.two .ident (B (args x a w)) (rebuild x r)) := by
  have s : SubOK (Glue36.Open.context .empty 1) Γ (args x a w) := Glue36.Applied.assigned hx ha hw
  have m := sameRebuild hx (decodeTyped hx ha hw) hr he
  exact m.conv (.ident ((productTyped hx).fn (.typeU 0)) (Glue36.Applied.targetTyped s)
    (rebuildTyped hx hr)) (.two (rebuildDecode x a w) (.refl _))

theorem sameFromPath (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (ha' : Judges Γ a' ((Product x).fn (.univ 0)))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hw' : Judges Γ w' (Categories.coherent (Product x) a'))
    (he : Judges Γ p (.two .ident (decode x a w) (decode x a' w'))) :
    Judges Γ (rebuildPath x p) (.two .ident (B (args x a w)) (B (args x a' w'))) := by
  have s : SubOK (Glue36.Open.context .empty 1) Γ (args x a w) := Glue36.Applied.assigned hx ha hw
  have s' : SubOK (Glue36.Open.context .empty 1) Γ (args x a' w') := Glue36.Applied.assigned hx ha' hw'
  have m := sameFromRecord hx ha hw (decodeTyped hx ha' hw') he
  exact m.conv (.ident ((productTyped hx).fn (.typeU 0)) (Glue36.Applied.targetTyped s)
    (Glue36.Applied.targetTyped s')) (.two (.refl _) (rebuildDecode x a' w'))
end Diagram38

end RSTT.FlatParameters.Derivation
