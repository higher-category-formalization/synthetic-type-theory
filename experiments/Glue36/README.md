# The gluing comparison in LICS Lemma 36

## 1. Pilot

A choice of local lifts on all lines restricts to a family of transports
on reparametrized vertical lines. For a line equipped with paths at both
ends, the resulting normalized transport is independent of these paths
and respects pointwise equality of lines. The proof uses function
extensionality and the set property of the interval.

For the line `t ↦ j ∨ t` the initial and final endpoint paths come from
the lattice structure. At `j = 0` comparison with the identity line gives
the actual transport from Lemma 35. Based path induction on the reversed
path `j = 0` supplies the missing fiber element over the lower endpoint.
A dependent split on the product base keeps the map well typed on an
arbitrary input, and computes on each input pair.

## 2. Integration

The pilot modules moved to `formalization/FlatParameters/FlatParameters`.
The three builds ending in `Glue36Map`, `Glue36Endpoints`, and `Glue36Flat`
passed 1,559, 1,595, and 1,605 jobs respectively. The map is available
at any base level. Evaluation over zero recovers the original input.
Over one, projecting onto the first component computes the normalized
transport at one. Comparison with the constant line and
`Stationary.ruleTyped` identify that transport with the identity using
the Segal and Rezk hypotheses at the upper fiber.

The Boolean endpoint map is constructed through the coproduct eliminator
with its two path computations. Its flat image being invertible is the
explicit Axiom 4 input. The counit square follows by flat elimination.
The resulting dependent case rule applies to a flat second coordinate.
For either of the first two base universes, the proof splits the product
with a motive retaining this coordinate and its witnessing path, and
returns the exact modal product used in Lemma 34.
The results here separate construction and endpoint calculation from
preservation of local edges.

## 3. Client and audit

Run `lake env lean -j1 ../../experiments/Glue36/Examples.lean` and
`lake env lean -j1 ../../experiments/Glue36/Checks.lean` from
`formalization/FlatParameters`. The client specializes the map to a square,
uses both endpoint proofs in a large base, and checks the A4 consequence
against the target of the total-map comparison. The audit covered 12,873
imported local declarations and verified five proof dependency tests.
Only `propext`, `Classical.choice`, and `Quot.sound` appeared in the
reported axiom lists.
