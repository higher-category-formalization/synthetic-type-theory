# Reedy model structure and homotopy pullbacks

Import `ReedyModel` and open `RSTT.Simplicial.Transfer.Reedy`.
Run `lake build` and `lake env lean Checks.lean` here. This downstream
package extends [Reedy](../Reedy/) with the HTT revision in
[lakefile.toml](lakefile.toml).

- [Structure](ReedyModel/Structure.lean) proves existence of a model
  structure with the required cofibrations, fibrations and trivial fibrations.
- [General](ReedyModel/General.lean) treats arbitrary bisimplicial weights in A.4.
- [Path](ReedyModel/Path.lean) proves the geometric contraction criterion
  and the lifting equation for a given reflexivity map.
- [Square](ReedyModel/Square.lean) compares a homotopy pullback with the
  map into a chosen pullback for a fibrant cospan.
- [Endpoint](ReedyModel/Endpoint.lean) applies this to (A.28).
- [Applied](ReedyModel/Applied.lean) gives one model for all three tests
  in `comparisons`. Each theorem needing a model uses a local instance.

Use `import Reedy` alone for the tests phrased in the HCFP lifting classes.
For the proof of A.4 alone use `import ReedyModel.General`.

## Split interpretation

Open `RSTT.Simplicial.Split` for the local universes model. All diagrams
in a display can live at any common Lean universe level.

* `Proper`, `Slice` and `Dependent` retain the levelwise weak equivalences
  of the HTT construction and prove the slice and dependent product laws.
* `LocalUniverses` instantiates split comprehension for Reedy fibrations.
  Its `TypeOver` operations close the displays under Π, Σ, unit,
  extension, identity and the contraction predicate.
* `Diagonal` supplies the path object and the universal lifting problem.
  Apply `Paths.curried` to `basedJ D M` for the chosen displays of the
  domain and motive. See `Paths.curried_beta` and `Paths.curried_pull`.
* `Criterion` characterizes internal contractibility by triviality of
  the pulled-back display. `Relative` constructs the arrow of RS 4.6
  for every inclusion of simplicial shapes and proves `axiom46_pull`.

See the [experiments and evaluations](../../experiments/Split/README.md).
These semantic operations do not add any rule to the syntax of Foundation.

## Open equivalences

`Fibers.equiv_iff` compares a section of the internal equivalence
predicate with levelwise weak equivalence of the map of total spaces.
`Fibers.witnesses` extends an already given proof along any mono.
In `ReedyModel.Restriction`, `Restriction.open_test` applies the
criterion over any base and `Restriction.transfer55` identifies the
restriction-equivalence side of RS 5.5 with HCFP's `IsSegalSpace`
at a Reedy fibrant input.

For the application of the two Foundation witnesses import
`ReedyModel.Transfer`. Inspect the hypotheses of `Geometry.open55` and
`Geometry.segal55`. Both are included in the audit.

## Open languages

The monic reader in this package specializes to the bare signature. For
arbitrary free type declarations, [OpenReedy](../OpenReedy/) uses the
split operations described above, including the general path objects.
It proves existence and determinacy for every well-typed derivation and
constructs the realization of the classifying model.
