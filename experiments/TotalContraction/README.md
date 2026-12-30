# Zero-dimensional test for the total map in Lemma 34

Let X be in U₀ or U₁, let A and B be small-valued families over X,
and let α be a dependent map. All these data are available under
a flat lock. The proofs below impose no categorical assumptions.

* `TotalContraction.restrictPoints` restricts invertibility of the
  total action of α to the flat product of invertibility of α(x).
* `overPoints` goes from that product to the flat product of
  contractions of the total fiber at a target point (x,b).
* `zeroTest` uses A5 in the level of X to deduce invertibility of
  the actual flat map of total spaces. The input proof of the
  flat product can itself occur in the ordinary context Γ.

## Evaluation and revision

Decoding paths uses the construction from [TotalReflection](../TotalReflection/).
The reverse map uses dependent sum elimination on the target, pairing
a point in the source with the action of the fiber inclusion on a path.
At a point of the graph the composite reduces to the identity by
computation on pairs, J and `ap` on reflexivity. Induction on an
arbitrary path gives a retraction. Hence contraction of the component
fiber implies contraction of the total fiber. The proof does not
require a global inverse of α. Using the applied motive of the pair
eliminator explicitly keeps this calculation within kernel memory limits.

The ordinary contraction proves invertibility of the constant map
into the interval power. This uses dependent function extensionality,
including the mixed universe case. The rule interface `Detects`
expresses A5 for the actual extraction map. It now gives a contraction
of the flat fiber. The comparison from this type to the fiber of the
flat map includes the path in the flat target. This step avoids moving
an ordinary proof through a flat lock.

## Checks

The [pilot](Examples.lean) checked the two directions together in
an open context. The forward proof reached 3,244 declarations, with
eleven required dependencies. It is independent of the raw universe
codes and the external comparison theorem. The integrated target
built in 931 jobs. The checks can be repeated in formalization/FlatParameters.

```sh
lake build FlatParameters.TotalCriterion
lake env lean -j1 ../../experiments/TotalContraction/Examples.lean
```
