# Fiber of the first projection of a pullback

Given small types `S`, `G`, and `A`, maps `k : S → A`, `l : G → A`, and
`f : S`, write `B = Σ u:S, Σ v:G, k u = l v`. The comparison from
`Σ z:B, z.1 = f` to `Σ v:G, l v = k f` sends
`((u,v,e),p)` to `(v,e⁻¹ · ap k p)`. The two input maps can have different domains.

## 1. Pilot

The experiment first checked the map, its inverse
`(v,q) ↦ ((f,v,q⁻¹),refl)`, and the right triangle. For the left triangle
it checked a dependent eliminator for the projection fiber. Two instances of
pair elimination reduce its reflexivity case to canonical triples. Based
path induction then permits an arbitrary path into the fixed point. Taking
the motive to be the left triangle reduces its base case to double reversal.
Keeping the two families of maps as applications in the intermediate formulas
avoided expanding the path terms during conversion.

## 2. Integration

The four checked modules moved to `formalization/FlatParameters/FlatParameters`.
`lake build FlatParameters.EdgeFront` passed all 631 jobs. The output
`EdgeComposition.frontTyped Γ` checks an actual term of the `isEquiv`
type of the comparison above. The proof uses the quasi-inverse criterion in
the syntax and keeps all path data.

## 3. Independent use and audit

From `formalization/FlatParameters`, run
`lake env lean -j1 ../../experiments/EdgeFront/Examples.lean` and
`lake env lean -j1 ../../experiments/EdgeFront/Checks.lean`.
The client applies the result to the identity of the interval and the
first coordinate of the simplex at zero. The audit passed for 5,647 imported
local declarations and three proof dependency tests. The only reported
axioms were `propext`, `Classical.choice`, and `Quot.sound`.
