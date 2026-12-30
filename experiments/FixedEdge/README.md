# Fixing the first edge in a relative horn

Use a specified base square D and its restriction to the triangular
region j ≤ i. Write T for its dependent sections and B for the pair
of sections on the bottom and diagonal with a path between their
initial values. For r : T → B and a bottom section y use

    ρ_y : (Σ t:T, (r t).1 = y) → (Σ b:B, b.1 = y)
    (t,p) ↦ (r t,p).

This keeps the whole witness p. It is independent of the corner path
in B. The comparison works for any predicate on bottom sections.

1. Given contractibility for all displayed boundaries whose first
   section satisfies the predicate, transport the predicate backwards
   along p. Rebuild the pair of boundary data and transport its
   contraction to the actual boundary. Use the labeled fiber
   contraction to obtain isEquiv(ρ_y).
2. Apply isEquiv(ρ_y) to the requested boundary with reflexivity
   as the added label. Reflect the contraction along the labeled
   retraction, retaining the given corner path.
3. Abstract the interval, order witnesses and D before using the
   proof-producing checker. Apply to the concrete interval and
   the literal local-edge predicate. This avoids treating beta
   conversion as definitional equality in the old closed checker.

The pilot checked both directions and the external-dependency audit
before promotion to [FixedHorn](../../formalization/FlatParameters/FlatParameters/FixedHorn.lean).
Run `lake env lean -j1 ../../experiments/FixedEdge/Examples.lean`
from formalization/FlatParameters after building it.

The input D is already specified. LICS Definition 19 also presents
the test by a single arrow between total diagram types. A comparison
with those total types must account for the change of the base
triangle and its specified restriction.
