# Descent for all dimensions of the comparison display

Import `FlatParameters.ComparisonConclusion` and open
`RSTT.FlatParameters.Probes`. The public conclusions live in
`Probes.Descent`.

* `atPoint` gives a derivation of locality at an arbitrary list of ordinary
  interval terms used to evaluate a flat cube of comparison data. For a list
  of length n it takes the unit tests on the descending two-simplex and the
  descending (n+1)-simplex.
* `atCube` specializes this derivation to the n fresh interval variables of
  `Unary.testPoint n`. Both n = 0 and positive n use the same proof.
* `allCubes` and `projectionTests` give the antecedent of the comparison
  projection's separation test for all n. Neither takes A6, an order estimate,
  nor an assumed lift in a positive dimension.
* `locality` uses A6 at level one to obtain `LocalCut.localUnary`.
  `gluing` applies it to the actual inner-family test over a category and
  the interval. This allows the unary bounds to remain local to simplicial
  targets. It does not establish a global normal form for arbitrary interval
  functions.

## Inputs and proof

The initial context supplies `Comparison.Units` for the comparison inclusion
V → I². These are candidate reflection units into simplicial types and one
instance of the universal property. The ambient term grammar has no
simplicial-reflector constructor. `Comparison.Tests` are the two flat A7
unit equivalences. `checks` requests them on each `Clipped.shape (n+1)`.
The original triangle query is extended to `Clipped.shape 2` by adding the top and terminal proofs. Its computation on the original two coordinates agrees by conversion, so `allCubes` uses only the single sequence of tests.
The A8 uses are internal applications of the tiny interval rule.
`Detection.SeparatesAt 1` with the derivability predicate is a rule supplied
to the last step, since the varying small simplicial target lives over a
level-one base. The result for an arbitrary conclusion predicate is
`reduction`. None of these inputs is registered as a Lean axiom.

1. For a target D local at T, prove that D is local at W if this holds
   under a variable of T. Extend a function W → D by taking a center for
   each parameter and then the center over T. The two triangles use
   recovery and function extensionality. Apply this with T a truncated
   comparison, using that the locality statement is a proposition.
   `sorted` recursively applies this rule by insertion sort, with separate
   ordinary comparison contexts for each branch. A branch never chooses a
   global ordering of the endpoints.
2. For a descending flag, insert a coordinate in every gap, including both
   outside gaps. `allSlots` constructs four rows simultaneously. Two insert
   either neighboring coordinate. The other two insert 1 or 0 at the vertex
   of the cut. Deleting the inserted position gives the same vertex, and
   the position list recovers the original evaluation order even when
   coordinates repeat. `Clipped.atChain` identifies the coordinates after
   clipping. `alongList` and `pairEqual` transport those paths to both
   readings of the test on the larger simplex.
3. `onFlag` obtains order between two flat interval cubes on the flag from
   order at flat inputs. Its disjunctions use the A7 lifts and the uniform
   face lemma from A8. Apply it twice to the three observations f(1) ∧ i,
   f(i), and f(1), where all the data (f,i,D,h) can vary. The flat inputs
   are handled by `fromTriangle`. The populated bounds give
   locality on the flag. Insertion sort now descends this to every ordinary
   point. `changeUnits` and `changeTests` prove the modal weakenings needed
   for every branch. Finally extend the parameter list one variable at a
   time and assemble the actual projection lifts.

## Reproduction

The first six pilot modules checked the local elimination, sorting, four
rows, and simultaneous substitution, then moved to the package. The next
seven used the clipped simplex construction and were checked against its
compiled interface before integration. From `formalization/FlatParameters`
run

```sh
lake build FlatParameters.ComparisonConclusion
lake env lean -j1 ../../experiments/ComparisonDescent/Examples.lean
lake env lean -j1 ../../experiments/ComparisonDescent/Checks.lean
```

The integrated target passed 843 jobs. Examples include a square without
any ordering premise and a seven-dimensional lifting test. The local audit
covered 7,665 declarations and twelve proof-dependency tests. It rejects
any axiom beyond the three standard Lean axioms, as well as a dependency
on the unrestricted unary estimate or earlier conditional gluing theorems.
