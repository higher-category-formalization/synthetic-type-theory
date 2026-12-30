# Descent into the split interpretation

The package links [typed descent](../DerivationSoundness/README.md)
with the [geometric operations](../Split/README.md). It checks the
interface in two directions.

* From the bottom up, `ground` realizes actual cube and face contexts
  and point substitutions using the finite chain in each degree.
  Both point comparisons agree as maps with codomain **the restricted
  context**. `telescope` and `mixed` propagate this through dependent
  telescopes. `move` identifies a shape under a weakened telescope
  with the product used for extension types. `member` identifies the
  graph of point evaluation with the corresponding substitution.
* From the top down, `Coordinates.Equations` suffices to build a
  realization on the quotient by judgmental equality. `read` pulls
  the result of a particular derivation back to an arbitrary input.
  `theorem55` applies this operation to both Foundation arrows and
  evaluates the resulting functions. In `open55` the target test
  uses the actual split Π, Σ and path displays. `segal55` compares it
  with the HCFP predicate at any Reedy fibrant object.

## Review of the interface

A face restriction involves the entire ordinary context. The new
`Basic.faces_cartesian` proves the pullback property by induction on
the telescope before descending to judgmental equality. The geometric
interpretation gives separation for these very restriction maps.
`covers` reduces the remaining Figure 3 input to the two local
computations on the branches. `Branches.glue` constructs an amalgam
for actual compatible semantic data. On restricting a cell the
selected branch may change. The overlap equality proves naturality
in this case. The amalgam is unique and commutes with base change.

The transfer of the two arrows is conditional. The hypotheses include
a coordinate system satisfying the local equations and agreement of
the two arrow classifiers with the displayed Π types at the chosen
input. They require neither a separately postulated realization nor an
identification of the semantic restriction test with the HCFP test.
The family S in `segal55` is the domain of the forward arrow and the
codomain of the reverse arrow. The comparison hypotheses specify
precisely this use of S. The later reviews below construct this evaluation for the current
unit-generated signature.

Run `lake build` and `lake env lean Checks.lean` here. The source
modules of a successful pilot become re-exports after promotion.

## Stage 2 review — selecting witnesses before descent

A telescope of mixed substitutions used to be restricted only through
`Basic.faces_cartesian`, which uses both kinds of tree independence.
The new route starts with a weaker tuple `Inputs`. Each variable can
have any witnessing typing at the substituted type. For each formation
and typing require existence of an evaluation witness after this tuple.
No comparison between the witnesses is assumed.

* `Witness.restrict` constructs one compatible telescope for each face
  restriction, choosing the new formation tree one variable at a time.
  Its square over the base is cartesian. The telescope can use a
  different derivation of well-formedness from syntactic weakening.
* `Geometry.localOfWitness` uses that square and separation of maps of
  bisimplicial sets. On the empty face only the underlying display of
  the type needs to be determined. On a binary cover even that follows
  from equality of the restricted elements.
* `Geometry.Layout.ofTy` constructs the Reedy display of every type by
  recursion on syntax and agrees with the displays of the chosen split
  operations. Term substitution, point substitution and type conversion
  all preserve it. Only the name of the family depends on values. The
  fallback for a missing shape inclusion is unreachable in a formation.
* Given evaluation in valid environments, `Reader.assemble` constructs
  the actual geometric context and variable maps and proves comprehension.
  `Reader.Action.basic` applies the comparison of stage 1. In particular
  any tracked mixed substitution now gives the canonical equality on
  types and terms. `Action.covers` supplies the Figure 3 consequences.

This is a reduction of the evaluator problem. The display alone does
not give a name. Construction of a Reader with its local Action laws
and compatibility with the type operations is still required. No
unconditional Reedy realization follows from these interfaces alone.

## Second review of the evaluation problem

The next experiment evaluates the five type constructors by recursion
on syntax. Its input is a relation R on a raw term, an assignment of
points and variables, an expected semantic family T, and a section of T.
`Named` calls R at the two endpoints of a path and at the prescribed
boundary of an extension. The two sorts of binders use different
assignments. No quotient of terms or universe of types is needed here.

* `Graph.factor` recognizes every legal assignment as a generalized
  element of the recursively interpreted context. Hence generic equality
  can be used at the two different shapes in `Graph.extEq`.
* `Graph.basic` computes both mixed actions, including the change of
  point variables inside a dependent ordinary telescope. `Graph.coherent`
  handles conversion at equal semantic families.
* `Graph.boundaryEq` opens the term in the large shape and restricts
  to the smaller one before point substitution. `Graph.restriction`
  also derives the restriction computation needed by 5.5.
* `Graph.origin` identifies the substitution of the center and
  reflexivity with the origin in the two-variable split path context.
  `Graph.jBeta` applies `Paths.curried_beta` after two applications at
  the newest variable. `Graph.jEq` compares the open motives over one
  telescope. It works with different annotations on the two sides.
* `Graph.equations` covers all clauses of `Coordinates.Equations`.
  `Graph.realization` and `Graph.recover` descend to the classifying
  category. The conclusion applies to an arbitrary derivation of the
  current system C, with the evaluator hypotheses below.
* `Graph.matchBoth` and `Graph.segal` can also be used before descent.
  They need computation on spines and the diagram restriction law.
  `Graph.segal55` uses the resulting realization. All three refer to
  a type already expressible in the source context. Specialization to
  arbitrary E still needs an interpretation of the free type symbol.

### Inputs to the graph construction

`Graph R` requires the variable and two weakening laws, mixed substitution
for R, functionality at fixed semantic family and totality on typed
terms in legal environments. `Graph.Operations R` specifies ordinary
abstraction and generic application, pairs and projections, open and
closed extension sections, reflexivity and the chosen split curried J,
and closure under the restricted steps of the comparison. These
properties require proof for one and the same R. The construction in this second review leaves R open. In particular, functionality
for a raw term in a semantic environment is stronger than independence
of two trees in one syntactic judgment. The accessibility theorem of the
previous experiment handles the latter under its local hypotheses.

This distinction affects the next design. A reading may need to retain
a typed environment and expected syntactic type internally, and then
prove that erasing them is safe. The mixed action needs to be tracked
through that erasure. Assuming the completed realization to construct
these readings would be circular.

## Third review — from operations to a concrete reader

There are two useful levels of generality.

1. The general criterion tests functionality on displays presented by
   syntax. `Hull` intersects all relations closed under the given
   operations. `Generated` uses variables, the split term operations,
   the canonical abort and gluing sections, weakening, mixed
   substitution and spine contractions. `Saturated` also closes under
   transport of an existing reading along a typed judgmental equality.
   Saturation is a generation principle. It does not by itself show
   that two generated values agree.
2. The present source has one ground type, unit. For this grammar an
   independent geometric argument supplies functionality, even for
   `Saturated`. The condition on the target is that the chosen paths
   preserve monic displays. The pilot proves that a valid such choice
   exists. On a monomorphism the relative diagonal is an isomorphism.
   Use that diagonal with identity reflexivity. For every other display
   use the general factorization. This choice is made before reindexing.

### Why the construction works

* `Consistent.convert` handles type conversion in both directions.
  `Consistent.paste` uses a common restriction of the branch readings
  to build the section on a union. `Consistent.abstractSection` uses
  the boundary equality at the smaller shape.
* `Consistent.all` simultaneously constructs names and term readings
  by induction on the derivation. Existence does not enter the
  hypotheses. For the least saturated relation the remaining test is
  functionality. `Saturated.criterion` also proves the converse from
  a graph closed under the same operations.
* The independent proof uses levelwise injectivity. Reindexing a
  monic display preserves it. A dependent function with that codomain
  is determined by its base, using the values at all restrictions of
  a cell. For a sum apply injectivity to both projections in order.
  For an extension use postcomposition on its whole outer shape.
  The identity step uses the chosen path property.
* `Layout.monic` applies these facts to the actual raw grammar.
  `Core.sections` gives uniqueness for a fixed family. It does not
  produce sections. The induction above produces sections from the
  typing trees. The two arguments together give `Core.equations`,
  `Core.realization`, `Core.recover`, `Core.substType` and
  `Core.substTerm`.

### Scope of the result

All ordinary contexts, including open terms, dependent variables,
nontrivial cubes, face covers and shape binders, are included.
The model contains arbitrary Reedy fibrations, but the current
unit-generated source can name only monic displays with this path
choice. `Core.represented` gives a useful obstruction. If the resulting
split family is literally the constant family at E, each level of E is
subsingleton. A free object of arbitrary size and homotopy type must
therefore enter through additional syntax or a different comparison.

The proof is not a determinacy argument for arbitrary type generators.
The separate theorem `Named.stable` reduces a test at generated
families to the corresponding identity-family test, by observation
at generic variables and projection of pairs. In an extended signature
each generator also needs a test. The statement does not assert that
every path object in an arbitrary Reedy model is monic.

### Application to Theorem 5.5

With the path choice installed in the library, `Core.matchBoth` gives
both `Matches` for any source type and any generalized element of the
context. `Core.criterion` applies the actual interpreted terms in those
classifiers. This result has no reader or matching assumptions. For
a free object, the [parameter experiment](../ParameterTransfer/README.md)
checks an expansion of the same two proofs at derived rules.
