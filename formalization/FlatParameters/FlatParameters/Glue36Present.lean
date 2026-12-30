import FlatParameters.Glue36Classified

/-! Read the preservation proof in an open family over a cylinder. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Applied
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Transpose (add)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def preservation :=
  let b := Product (.var 4)
  (GluingHorn.LocalCut.localUnary 0).fn
    ((Categories.pointSimp b (.var 3)).fn
      (Preserves b (.var 3) (B restrict) (map restrict)))

variable {Γ : Env} {x a u w c p : Expr}
theorem presents (hp : Judges (Transport35.Product.stage .empty 1) p preservation)
    (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    let s := args x a w
    (∃ z, Judges Γ z (Categories.four (Product x) (B s))) ∧
    ∃ k, Judges Γ k (Preserves (Product x) a (B s) (map s)) := by
  have t := Categories.tailTyped hu
  have inner := Triangle.promoteTyped (productTyped hx) ha (Categories.tailTyped t).fst
  have v := hp.replace (assignStage hx ha t.fst inner hw)
  unfold preservation at v
  simp only [sub_fn,subPreserves,Categories.pointSimp,Display.sub_sections,sub_Product,
    constSub _ (Categories.simplicialTyped .empty),B,map,compose] at v
  exact ⟨classified hc hx ha hu hw,_,(v.applyFn hc).applyFn hu.fst⟩

end RSTT.FlatParameters.Derivation.Glue36.Applied
