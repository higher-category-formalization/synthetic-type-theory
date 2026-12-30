# Cube detection and uniform comparisons

Run from the repository root with Lean 4.36.0 on PATH.

```sh
cd formalization/FlatParameters
lake build FlatParameters.UnaryOrigin
lake env lean -j1 ../../experiments/UnaryDescent/Checks.lean
lake env lean -j1 ../../experiments/UnaryDescent/Examples.lean
```

The modules were first checked under `experiments/UnaryDescent/FlatParameters/`
using `lake env lean -j1 -DElab.async=false -R ../../experiments/UnaryDescent`
with `-o .lake/build/lib/lean/FlatParameters/NAME.olean` and the pilot source.
Only the integrated sources remain. Import `FlatParameters.UnaryOrigin` directly.
The examples use the namespaces `RSTT.FlatParameters.Derivation.GluingHorn.Unary`
and `RSTT.FlatParameters.Probes.Comparison`.

## 1. One application of cube detection

For an interval map `f` and a point `j`, write
`W(f,j) = (f(1) ∧ j ≤ f(j)) × (f(j) ≤ f(1))`.
The comparison display is the first projection from the total space of

```
base = (I → I) × I × (Σ D : U₀, simplicial D)
law(f,j,D,d) = isEquiv (D → (W(f,j) → D))
```

where the map takes a value to its constant function. The fiber is a
proposition in U₀. Both the base and total space live in U₁.
`Unary.witnessTyped` and `Unary.embeddingTyped` prove these properties.
`Unary.useSectionTyped` turns invertibility of this projection into
`LocalCut.localUnary`, the hypothesis used by the dependent gluing proof.

`Detection.SeparatesAt` expresses the A6 rule with external dimensions.
Its level-zero case agrees by definition with `Detection.Separates`.
`Unary.reduction` needs the rule only at level one, applied to this
single projection. Its output relation is a parameter. The specialization
`Unary.gluing` asks for actual syntactic witnesses in the receiving theory.
An external semantic theorem detecting weak equivalences alone does not
supply this rule for the smaller syntax.

For each dimension, `Unary.testTyped` constructs the A6 equivalence
from a lift of one fresh flat cube with its projection path. The proof
of `Detection.largeCubeTyped` thickens a small exponent by a contractible
coordinate `Σ Y : U₀, X = Y`. It then transports the embedding through
equivalences of function types. This avoids a cumulativity premise.
`Unary.fromCubes` constructs the lifts recursively from pointwise
locality after adjoining ordinary interval variables. `SmallPower.mixedChecked`
derives the required equality of functions into U₁ by restriction from
the enlarged exponent.

## 2. How A7 and A8 enter

Here `B = I × I`, `V = Σ x : B, ∥(x₁ ≤ x₂) + (x₂ ≤ x₁)∥`, with
projection `π : V → B`. The two face inclusions into V may overlap.

* `Probes.jointCubes` uses the existing A8 term and its dependent
  transposition in every finite dimension. A flat family of propositions
  on the cube power is transposed to a proposition family on the original
  object. Joint coverage supplies its section, which transposes back.
  `Comparison.uniformFace` applies this to the two face inclusions. It
  gives a truncated sum of lifts of the **whole** flat cube, with paths.
  This step uses neither a simplex comparison nor a choice of branch.
* `Comparison.localTyped` proves that restricting functions into a
  simplicial type along π is an equivalence. `Comparison.Units` specifies
  two simplicial targets SV and SB, their units, and the universal
  property of the unit of V with target SB. `Comparison.Tests` is exactly
  the pair of equivalences of flat postcomposition with those units at
  the indicated shape, as in A7. `Comparison.fromTests` uses them to lift
  a flat pair through π. The underlying syntax lacks a reflection former
  and an A7 rule. The unit data and these tests are explicit inputs.
* `Comparison.throughSimplex` applies the two results successively to
  any flat cubical parameterization of the tested shape.
  `Comparison.sortedSquare` uses the previously derived sorting map
  into Δ². `Comparison.flatBounds` tests the pair `(f(x), t)` on
  `t ≤ x`. If the first coordinate is always smaller or equal, take
  `t = 0` to deduce `f(x) = 0`. In the opposite case take `t = x`
  to deduce `x ≤ f(x)` and `f(1) = 1`. Truncation elimination is used
  separately for each inequality, using the interval's set property.

`Comparison.forFlatMaps` packages the result as the modal product
`∀ (f :♭ I → I), ∀ (j : I), W(f,j)`. Only f has a flat annotation.
The argument uses A2, the named reflection data and two Δ² instances of
A7, plus A8. It requires no endpoint dichotomy from A4.

## 3. What remains for gluing

`Comparison.atOrigin` discharges dimension zero of the display test
using the flat-map result. The product W is then an inhabited proposition
so every type is local for W. `Comparison.remaining` identifies the
remaining obligations with `Comparison.positive`. At each n above zero
one has a fresh flat n-cube of the base, followed by n ordinary interval
variables. The target is the value of `law` at that evaluation. A map
obtained by evaluating the cube at those ordinary variables cannot in
general be put under the flat lock. The obstruction is illustrated by
the access check in `Examples.lean`.

`Comparison.gluingFromPositive` combines the positive-dimensional
obligations, the two Δ² tests and unit data in the fresh flat datum
context, and the level-one separation rule. It returns the original
dependent inner test of the gluing family. The positive-dimensional
locality witnesses and the missing rules remain explicit premises.
This result does not establish the unrestricted unary bounds or Phoa
in the raw calculus.

The pilot, integrated build, declaration audit and independent examples
all passed. The audit traverses the imported local declarations and checks
eight dependency lists, including the use of the transpose and the
absence of the unrestricted unary hypothesis in the main proofs.
