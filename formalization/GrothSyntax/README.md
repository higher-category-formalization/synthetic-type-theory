# Reading dependent sums and transport in the universal family

This experiment specializes the open Reedy semantics to two free type
symbols. The first denotes the small-space classifier `Spaces`. The
second denotes the family `pointed` above it. The codes and the total
space live in Lean universe `u+1`. Throughout, `El` abbreviates the
application of the second symbol to a term of the first type.

The namespace is `RSTT.Simplicial.Split.Groth`. The package uses
[SpaceBridge](../../formalization/SpaceBridge/) and its pinned HCFP
dependencies. Only [Bridge](GrothSyntax/Bridge.lean) imports the external
comparison of the action with pointed evaluation.

## The total space and maps of families

[Total](GrothSyntax/Total.lean) and [Maps](GrothSyntax/Maps.lean) work
for every `External.Input` with a Reedy fibrant X and a Reedy fibration
p from E to X. Write W for an arbitrary bisimplicial parameter.

* `chosen` identifies the open model's chosen interpretation of the
  literal type `Σ (x : X), El x`. The graph calculation uses the same
  full signature as the covariance calculation.
* `points I W` is a bijection of its sections with maps W → E.
  `projection` evaluates both projections on every such map.
  `natural` and `inputPull` keep the actual maps under reindexing.
  `SumIso.totalIso` realizes the comparison by an isomorphism of
  bisimplicial sets over X. Its components agree with `points`.
* For maps x, y from W to X, the decoded types have total spaces
  given by the pullbacks of p. `Morphism.classify` identifies maps
  between them over W, written as sections over the domain, with
  values of the ordinary function type. The four-variable derivation
  `Morphism.applied` has term `(y, f t)` in the context
  `x y : X, t : El x, f : El x → El y`. `Morphism.computes` applies
  open soundness and uniqueness of evaluation to show that the
  resulting map W → E is the actual action of f on t.
* `identityMap`, `composition`, `natural`, `action` and `arrowPull` in
  `Morphism` give the laws for maps over W, their evaluation and the
  reindexing of their classified function terms. These laws concern
  strict maps over the base. The comparison of derived mapping spaces
  of diagrams with spaces of sections requires further geometry.

## The chosen external presentations

[Row](GrothSyntax/Row.lean) specializes the comparison of functions to
codes a, b over W. `Row.functionEquiv` identifies Π values with strict
maps over W between `SpaceBridge.decoded a` and `SpaceBridge.decoded b`.
The explicit comparison `Row.chart` uses the chosen pullback of the
generic family. `Row.chart_comm` relates the map on these total objects
to the action calculated by `Morphism.computes`.

The strict maps restrict to actual maps between the `genericAt` pullbacks
on row zero. `Row.rowIdentity` and `Row.rowComp` check the functor laws.
When W is Reedy fibrant, `Row.represented` applies `SpaceBridge.liftBetween`
to show that every such row map comes from an ordinary Π value.
This proves surjectivity for strict maps. It leaves open homotopical
full faithfulness and says nothing about definability by closed RSTT
terms.

## Transport

[Action](GrothSyntax/Action.lean) and [Endpoints](GrothSyntax/Endpoints.lean)
assume that p is a Reedy left fibration. The proof uses this assumption
to supply a value of the RS §8 covariance formula in an ordinary
variable. The second variable holds a line paired with a point above
its source. This is the actual start type of that formula. No definable
closed covariance term is assumed.

The term `out` is typed by `Covariant.act`. The line is first read as an
empty-boundary diagram, then as an arrow with the prescribed endpoints.
`readEdge` uses open soundness for the judgmental β rule of abstraction.
`lifted` opens the chosen lift, verifies its initial condition and
identifies its endpoint as the evaluation of `out`. The main theorem
`transport` carries this result along the interval comparison to the
actual horizontal simplex, retaining both endpoint equations.

[Bridge](GrothSyntax/Bridge.lean) specializes to `universeInput` and
`DirectedUniverse.generic_left`. For any simplicial set K at the code
level, a right mapping space probe w between codes c and d and a point x
over c, `Bridge.realizes w x hx` supplies a probe and a reading of the
internal transport. The witness retains the evaluation judgment in the
legal open environment.

1. `Bridge.Reading.vertical` gives a vertical homotopy of the two lifts
   over the same line and initial point. These lifts come from the A.29
   section used for directed univalence and the interpretation of the
   ordinary transport term.
2. `Bridge.comparison` uses `SpaceBridge.inducedEvaluation` to fix one
   overcategory input. Its two components are the right mapping space
   map induced by `decodeSpaces` and the decoded input point. For each
   of the two actions, the decoded endpoint is homotopic to HCFP's
   `pointedMappingYonedaAdjoint` at that same input. Both homotopies
   live in the fiber over the decoded d.

The second comparison uses HCFP's theorem about transport of pointed
spaces. Keep this comparison separate from any independent transfer
of Yoneda full faithfulness. The first comparison is internal to the
bisimplicial model.

## Assessment and checks

The existing two declarations suffice for the generic family, its total
space, family maps and the transport calculation. The results use no new
universe constructor, univalence rule or modal syntax. They give no
internal coding scheme for arbitrary types. The homotopies compare actual
chosen maps on arbitrary probes. Coherent choices of all comparison
homotopies as both endpoints vary remain a separate question.

Run `lake build` and `lake env lean -j1 Checks.lean` from this directory.
[Checks](Checks.lean) audits the namespace for axioms beyond the standard
three, traces uses of open soundness, the §8 action and the imported
comparison theorems, and excludes the listed external full faithfulness
results from these dependency paths.
