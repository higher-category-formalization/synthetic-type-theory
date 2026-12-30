# Reading RS 5.5 at a free type parameter

This package connects the two **primitive Foundation derivations** of
Theorem 5.5 at a declared type X to HCFP's `IsSegalSpace`. The result
is conditional on an actual reader and on its behavior on elementary
constructors. All declarations live under
`RSTT.Simplicial.Split.Parameter`.

The dependency is the current [ReedyModel](../ReedyModel).
Run `lake build` and `lake env lean Checks.lean` in this directory. The latter
checks the axioms of declarations in this package and verifies direct
uses in specified proof bodies, including Lean's local auxiliary proofs.
The first successful run audited 126 declarations and eleven bodies.
The pair of syntactic witnesses uses only `propext` and `Quot.sound`.
The geometric comparison also uses `Classical.choice`.

## Which statement is compared

[Free](SegalParameter/Free.lean) takes the simplicial language with one
nullary declaration. `Free.formation` uses the generic instance of
`symbolF`, and `Free.proofs` specializes `Segal.theorem55` at that
formation. A choice of Reedy fibrant bisimplicial set E is independent of
the syntax.

Given semantic coordinates D at this language, take an input g over the
empty point and ordinary contexts. `Free.predicate D g` is the pullback
of the interpreted type `Segal.isSegal X`. The statement obtained by
`Free.viaRealization` is

```lean
Nonempty (Free.predicate D g).Value ↔ IsSegalSpace (obj E)
```

The arrows used to pass between this predicate and the geometric
restriction test are actual sections, returned by `Free.interpreted`.
Both are obtained by applying `Classifying.interpret` to the typed
terms from `Free.proofs` through the classifier functor of D. The
target theorem is an equivalence of **inhabitation propositions**.
It asserts no inverse laws for the particular sections.

## What the reader must supply

- `D.Basic` supplies typed coordinates, comprehension and reindexing
  at raw syntax. [Stages](SegalParameter/Stages.lean) derives context
  extension, the newest variable, older variables and weakening over
  arbitrary parameters. These are the structural laws of the existing
  [profile](../ReedyModel/ReedyModel/Parameter/Profiles.lean)
  in a language with an arbitrary list of declaration arities.
- `OpenCore.Constructors` records local equations for Π, Σ, identity,
  shape diagrams and the abstraction of a generic diagram over a smaller
  shape. The last formula opens the section and curries its restriction.
  [Constructors](SegalParameter/Constructors.lean) propagates all five
  equations along arbitrary parameters by the comprehension square.
- `OpenCore.Beta` asks only for the β step of that generic restriction.
  This yields the profile's application rule. Together with the two
  preceding items, it suffices to use the coordinates directly in
  `Free.segalSpace`. For `Free.viaRealization`, the complete
  `D.Equations` supplies both `Basic` and that β step. Equations
  expressing congruence alone do not identify a chosen geometric
  operation, so the five local equations remain explicit.
- `Free.Assigned D h` identifies only the **display** of D's generic
  slot with the display E → 1. Uniqueness of maps into 1 fixes the
  name at all stages. `Free.occurrence` uses `Basic.apply_symbol`
  to check all occurrences, even in nonempty contexts. With the usual
  geometric base, `Free.input` supplies g from the empty point assignment.
  No element of E, monicity of E → 1, or representability by a type of
  the bare language is required.

## Where the comparison is proved

[Read](SegalParameter/Read.lean) applies the profile to the expanded
homotopy-fiber test. `classifiers` derives both arrow classifier equations.
The reader is never asked to certify the two implications or the
restriction criterion as preconditions. `directions` reads the full
proofs at these classifiers. `map_read` recovers the actual term and
`read_natural` proves stability under parameter change. The equations
`read_through` and `Free.recover` identify
the results with the quotient-based realization when available.
`Free.external` uses the previously proved `Parameter.tested` for the
last comparison from the geometric restriction test to HCFP.

[Arity](SegalParameter/Arity.lean) additionally uses a slot of any valid
signature with any well-typed mixed arguments. The result at that
occurrence is the open triviality test on the corresponding pullback of
the generic slot. Only the specialization to an absolute object invokes
the Segal-space criterion.

## Assessment and integration

The previous [passage proof](../ReedyModel/ReedyModel/Parameter/Scheme.lean)
interprets a certificate for a polymorphic scheme by geometric steps.
It gives an independent external criterion without a primitive reader.
The previous [coordinate proof](../ReedyModel/ReedyModel/Parameter/Comparison.lean)
uses the bare language. The new comparison targets the interpreted Segal
formula at a free symbol and uses the terms themselves. [OpenReedy](../OpenReedy/) supplies the reader and its global
equations. [FreeSegal](../FreeSegal/) proves the constructor equations
and constructs the input for each fibrant object. The older `Core` API
continues to use the empty list and its separate choice of path objects. The main new interfaces are the local β
condition, explicit sections with their realization equations, the mixed
declaration instance and the free input criterion. The direct comparison
does not require identification of the entire Segal classifier with the
geometric nested product of composable edges.
