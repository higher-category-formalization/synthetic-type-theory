import FlatParameters.AdjustedTransport

/-! Independent clients of the open component comparison. -/
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open Triangle39 (base)
open TriangleAssembly (conditionAt condition)
variable {Γ : Env} {x a w d : Expr}
variable (hx : Judges Γ x (.univ 1))
  (ha : Judges Γ a ((base x).fn (.univ 0)))
  (hd : Judges Γ d (Categories.four (base x) a))
  (hw : Judges Γ w (Categories.coherent (base x) a))
include hx ha hd hw

example {z t : Expr} (hz : Judges Γ z x) (ht : Judges Γ t (.basic .interval)) :
    ∃ p, Judges Γ p (conditionAt x a w z t) :=
  AdjustedTransport.component hx ha hd hw hz ht

/-- Generalize the component comparison to every pair in X × I. -/
example : ∃ p, Judges Γ p (condition x a w) :=
  TriangleAssembly.byPoint AdjustedTransport.component hx ha hw hd

#print axioms AdjustedTransport.component
