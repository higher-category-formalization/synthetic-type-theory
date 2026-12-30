import FlatParameters.Glue36Classified

/-! The actual gluing associated to the family on a cylinder over the decoder. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Client
open TT
open RelativeGluing (Product productTyped)
open Applied

def a := MarkedRows.pulled TT.cat TT.objects
example {Γ : Env} {v : Expr} (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    ∃ w z, Judges Γ w (Categories.coherent (Product TT.cat) a) ∧
      Judges Γ z (Categories.four (Product TT.cat) (B (args TT.cat a w))) := by
  have x := Categories.categoryTyped Γ
  have f := Categories.objectsTyped Γ
  obtain ⟨_,k⟩ := MarkedRows.pulledFour x f (Categories.decoder Γ)
  obtain ⟨_,q⟩ := classifiedFromFour hc x (MarkedRows.pulledTyped x f) k
  exact ⟨_,_,choicesTyped k,q⟩

example {Γ : Env} {x a u v e : Expr} (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (he : Judges Γ e (A4.four 0)) (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hu : Judges (Γ.lock .flat) u (Categories.four (Product x) a)) :
    let s := args x a (choices u)
    (∃ z, Judges Γ z (Categories.four (Product x) (B s))) ∧
    ∃ d, Judges Γ d (TotalContraction.pointwise (Product x) a (B s) (Applied.map s)) := by
  have data := Categories.tailTyped hu
  have inner := Triangle.promoteTyped (productTyped hx) ha (Categories.tailTyped data).fst
  exact ⟨classifiedFromFour hc hx.fromLock ha.fromLock hu.fromLock,
    forGlue (by decide) he hx ha (choicesTyped hu) data.fst.fromLock inner.fromLock⟩

end RSTT.FlatParameters.Derivation.Glue36.Client
