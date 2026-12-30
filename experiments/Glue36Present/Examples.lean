import FlatParameters.Glue36Present

/-! Apply the open comparison to the choices supplied by the four tests. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Client
open TT Transport35.Product
open RelativeGluing (Product)
open GlueLift (Preserves)

example {Γ : Env} {x a u c p : Expr}
    (hp : Judges (stage .empty 1) p
      ((GluingHorn.LocalCut.localUnary 0).fn ((Categories.pointSimp (B 5) (A 5)).fn
        (Preserves (B 5) (A 5) (bundle X A W 5) (glue X A W 5)))))
    (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a)) :
    let s := Applied.args x a (Applied.choices u)
    ∃ k, Judges Γ k (Preserves (Product x) a (Applied.B s) (Applied.map s)) :=
  (Applied.presents hp hc hx ha hu (Applied.choicesTyped hu)).2
end RSTT.FlatParameters.Derivation.Glue36.Client
