import FlatParameters.Glue36BaseFlat

/-! The lower transport law and pointwise equivalence for the instantiated map. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Client
open TT
open RelativeGluing (Product Map)
open Applied

example (Γ : Env) {r h : Expr}
    (hr : Judges (Open.context Γ 0) r (Categories.pointRezk (Open.base 3) (Open.a 3)))
    (hh : Judges (Open.context Γ 0) h (Triangle.inner (Open.base 3) (Open.a 3))) :
    ∃ q, Judges (Open.context Γ 0) q (baseLaw Open.x Open.a Open.w 3) :=
  ⟨_, ((Open.baseTyped Γ 0).applyFn hr).applyFn hh⟩

example {Γ : Env} {e x a w r t : Expr}
    (he : Judges Γ e (A4.four 0))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hw : Judges (Γ.lock .flat) w (Categories.coherent (Product x) a))
    (hr : Judges Γ r (Categories.pointRezk (Product x) a))
    (ht : Judges Γ t (Triangle.inner (Product x) a)) :
    let s := args x a w
    Judges (Γ.lock .flat) (Applied.map s) (Map (Product x) a (B s)) ∧
    ∃ q, Judges Γ q (TotalContraction.pointwise (Product x) a (B s) (Applied.map s)) :=
  ⟨mapTyped (assigned hx ha hw),forGlue (by decide) he hx ha hw hr ht⟩

end RSTT.FlatParameters.Derivation.Glue36.Client
