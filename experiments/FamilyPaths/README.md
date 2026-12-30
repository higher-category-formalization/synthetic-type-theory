# Recovering a name from an equivalence over the base

[FamilyIdentification](../../formalization/FlatParameters/FlatParameters/FamilyIdentification.lean)
uses the actual total map over X. Restrict the equivalence to every
fiber, apply the inverse to the canonical identity-to-equivalence
map, and use dependent function extensionality. This yields a path
of families even for a small base and a large codomain of types.

[FamilyNames](../../formalization/FlatParameters/FlatParameters/FamilyNames.lean)
proves that decoding is an embedding. It uses the proof of
propositionality behind Lemma 32 and powers the embedding by any X
in U₀ or U₁. For the mixed case the exponent is thickened by a
contractible extra coordinate. This removes a size restriction in the
earlier uniqueness argument. [FamilyRecovery](../../formalization/FlatParameters/FlatParameters/FamilyRecovery.lean)
then compares two names, retaining the decoding paths. If the original
names are (r,q) for A and (s,t) for B and the equivalence gives
p : A = B, the output is a path (r,q·p) = (s,t) in the fiber over B.
Projection gives a path r = s.

[FamilyEndpoints](../../formalization/FlatParameters/FlatParameters/FamilyEndpoints.lean)
combines this with Lemma 34 for a flat map on X × I. A4 reduces the
test to the two endpoints. With locked witnesses, A3 gives equality
of the flattened classifying maps.

## Review

The endpoint argument still takes preservation of marked edges and
the two endpoint tests as input. The specialized comparison of
Lemma 36 must discharge them. An equality of maps of codes does not
by itself specify how its two endpoint paths act on a chosen map
between fibers. These computations matter for Corollary 38.

The [audit](Examples.lean) checks the change in dependencies between
the two steps and rejects use of the external comparison throughout.
A3 already occurs in the general test via the flat fiber comparison.
Run `lake env lean ../../experiments/FamilyPaths/Examples.lean` after
building `formalization/FlatParameters`.
