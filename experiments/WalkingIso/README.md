# From inverse triangles to paths

The client [Examples.lean](Examples.lean) is checked from
[FlatParameters](../../formalization/FlatParameters/) with
`lake env lean -j1 ../../experiments/WalkingIso/Examples.lean`.

For u,v : Δ² → Z assume agreement of u on 01 with v on 12. Assume
also that u on the diagonal agrees with b after collapse of I to the
unit type, and similarly for v and another map w. All three agreements
are pointwise paths. If Z satisfies the predicate `TT.rezk`,
`Derivation.Push.walkingNullity` gives

$$
   \prod_{s,t:\Delta^2} (u(s)=u(t)).
$$

In particular one can compare the ends of the shared edge. This proof
requires no simpliciality, inner condition or external category theorem.

## Proof review

* The [pushout declaration](../DependentPushout/) has a dependent
  compatibility type. A direct use of a pointwise path would silently
  identify transport in a constant family with the identity. The first
  experiment derives that conversion by path induction.
* Use the center of the restriction fiber. Project the boundary
  computation to obtain both function paths. This yields the
  nondependent operation used for all three pushouts.
* Attach a cap to the first long edge. Evaluating the first function
  path along the second edge and concatenating with its specified
  comparison supplies the agreement for attaching the second cap.
  Contract any map on the final object using the specified locality
  equivalence. Pull this contraction back along the inclusions,
  transporting across the function paths.
* Finally instantiate the first span with the actual 01 and 12 sides,
  take both remaining maps along 02, and check that the result is
  definitionally the iterated pushout in `TT.walking`.

The argument supplies a path from given inverse diagrams. For
Lemma 31 one must still construct the diagrams and account for the
specified starting path. In particular this argument does not infer
inverse diagrams from the mere existence of a local lift.
