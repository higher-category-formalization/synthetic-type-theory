# Comparing the horn retraction with ordinal geometry

The package compares the two tetrahedral constructions of [RS 5.21](https://arxiv.org/pdf/1705.07442v5#page=29) with the ordinal retraction underlying the lifting proofs in [Weighted](../Weighted/README.md). It also gives ordinary Lean theorems on strict extensions for every inner horn and preservation of composition by maps of ordinary nerves. All declarations are under `RSTT.Simplicial.Transfer.Geometric`.

## What is compared

- [Coordinates](Geometric/Coordinates.lean) writes a simplex `a : Arrow m d` as a decreasing tuple. Its coordinate `i` is the length of the final segment where the value of `a` is at least `i`. This is an element of `Fin (m+2)`. The comparison commutes with arbitrary simplicial operators, including degeneracies.
- [Comparison](Geometric/Comparison.lean) transports the ordinal retraction to a retract of the actual shape inclusions, in all dimensions and at every inner index. For `i : Λᵈⱼ → Δᵈ` and `q : Λ²₁ → Δ²`, the larger arrow is the pushout product `i □ q`. Its source is the union of `Λᵈⱼ × Δ²` and `Δᵈ × Λ²₁`. The construction uses the square of the union inclusion, so the proof covers the source, target and their compatibility.
- [Tetra](Geometric/Tetra.lean) specializes this result to `Segal.Split.Side`. It defines the horizontal maps `cut` and `diagonal` by the ordinal construction. Theorems `cut_encode` and `diagonal_encode` identify their values with `Weighted.Clamp.cut` and `Weighted.Clamp.classify`. Theorems `cut_spec` and `diagonal_spec` give the following coordinate laws on actual shape values for every horizontal and vertical degree.

| Side | Cut of `((x,y,z),(s,t))` | Second factor of diagonal |
| --- | --- | --- |
| `omit1` | `(max x s, min y t, min z t)` | `(x,y)` |
| `omit2` | `(max x s, max y s, min z t)` | `(y,z)` |

The Lean statements implement each maximum or minimum by testing the order of the two natural number values. In general the cut raises coordinates through `j` by the first threshold and lowers later ones by the second. The section uses the two coordinates numbered `j` and `j+1`. The table uses the face numbering of the shape definitions. The second displayed horn on [p. 30](https://arxiv.org/pdf/1705.07442v5#page=30) retains the equality of coordinates 2 and 3, so its missing face is 1.

The [joint comparison](../Comparison521/README.md) identifies the maps of the [independent syntax interpretation](../SimplicialSound/README.md) using `cut_unique` and `diagonal_unique`. Given the commutative squares, `rimCut_unique` and `rimDiagonal_unique` also determine the two source maps. The branch interpretation must check every reachable leaf on ties. The ordinal comparison itself uses no tie-breaking procedure.

## Extensions and parameters

[Dependent](Geometric/Dependent.lean) acts on `Families.Extension.Term` from [SimplicialModels](../SimplicialModels/README.md). Given a display `p : E → P`, a family `a : W × Δᵈ → P` and a section prescribed on `W × Λᵈⱼ`, `Retract.up` extends the indexing domain by pulling back along the cut. The family and its boundary change together. Restriction along the diagonal gives `Retract.down`, with `down_up` and both reindexing laws. These results allow any display and parameter object.

[Filling](Geometric/Filling.lean) specializes to diagrams in an arbitrary bisimplicial set `X` with fixed boundary `h`. For both tetrahedral horns, `down (up t) = t` and both maps commute with changes of parameter. The theorem `walls` descends extension of compatible fillers along any parameter map. No uniqueness hypothesis is needed for that theorem.

## Strict filling and ordinary nerves

The next results require a **strict inverse** of the restriction on powers for the 2-horn. This implies a lifting condition and supplies unique fillers, a stronger hypothesis than the [Appendix A.21](https://arxiv.org/pdf/1705.07442v5#page=75) tests. Those tests for general bisimplicial sets live in Weighted and SimplicialModels.

1. [Product](Geometric/Product.lean) gives the strict counterpart of 5.20. Currying and the inverse fill the product from one piece of its boundary. Uniqueness gives agreement on the other piece.
2. [Strict](Geometric/Strict.lean) transfers the inverse to a retract. [AllHorns](Geometric/AllHorns.lean) combines this with the comparison. Given an inverse of the interpreted 5.5 term, `fromInterpreted` supplies an inverse of restriction on every inner horn. For any ordinary category `C`, `onNerve` uses the strict inverse already constructed for its vertically discrete nerve. `nerveFill`, `nerveUnique` and `nerveNatural` apply with any parameter `W`. In dimension three `tetrahedron_at` computes the chosen solution by applying `down` to the chosen solution on the union. Its reverse `tetrahedron_up` uses uniqueness.
3. [Functors](Geometric/Functors.lean) proves naturality in the target. For the 2-horn it uses the square of the interpreted 5.5 term. Reading the diagonal as composition and the two sides as inputs yields `Nerves.map_seq`, the [6.1](https://arxiv.org/pdf/1705.07442v5#page=31) comparison for every composable pair. [Strings](Geometric/Strings.lean) supplies the parameterized horn for each pair and checks degeneracies. [Recognize](Geometric/Recognize.lean) recovers ordinary functors from arbitrary maps between these nerves and proves the two round trips.
4. [Display](Geometric/Display.lean) proves that the extension display has a strict inverse whenever the two restrictions on total space and base have strict inverses. In particular every ordinary functor admits the construction on all inner horn weights. The chosen section lies over the specified base simplex and agrees with the supplied boundary.

## Directed arrows and the two compositions in §6

There are three descriptions of a natural transformation in this test. The first uses a term of a fixed-boundary extension into a power, the second a map on a product with the horizontal interval, and the third ordinary components satisfying naturality. These are related by two-sided constructions.

- [Components](Geometric/Components.lean) exchanges a power by any `A` with a fixed-boundary extension along any `i`. This gives the [6.3 and (6.4)](https://arxiv.org/pdf/1705.07442v5#page=32) comparison in every parameter context `W`. The theorem `Components.powerInverse` also carries a strict inverse to the function object.
- [Paths](Geometric/Paths.lean) uses the inclusion of `boundary₁` in `simplex 1` from [the directed hom type](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Arrow.lean). `Directed F G` is an interval diagram from `F` to `G`. The two components of its boundary encode precisely the endpoints. `term` and `ofTerm` pass between these diagrams and `Diagrams.Fill`. Precomposition and postcomposition act on their underlying maps by the power operations.
- [Squares](Geometric/Squares.lean) obtains [6.6](https://arxiv.org/pdf/1705.07442v5#page=33) from the two triangles of the naturality square in an ordinary nerve. [Transformations](Geometric/Transformations.lean) constructs the inverse comparison. For a simplex in a product with the interval the mixed edges are determined by a composite. The naturality equation ensures that these edges satisfy the string composition laws. Thus evaluating at objects retains enough data to reconstruct the full map. In [Correspondence](Geometric/Correspondence.lean), `Nerves.transfer` and `Nerves.realize` identify actual fixed-endpoint terms in the power with ordinary transformations. This last assertion uses the nerve hypotheses. For general bisimplicial sets the components of 6.3 are a map varying over the full parameter object.
- [Vertical](Geometric/Vertical.lean) glues two directed arrows on the ordinal 2-horn, fills it by the target inverse transported across the 5.5 comparison, then restricts to the diagonal. `Nerves.component_vcomp` and `Nerves.component_id` recover the ordinary formulas of [6.5](https://arxiv.org/pdf/1705.07442v5#page=32).
- [Interchanger](Geometric/Interchanger.lean) builds the square of [§6.3](https://arxiv.org/pdf/1705.07442v5#page=33) with arbitrary objects. Horizontal composition is its diagonal. The types of the composites give maps from `A` to `C`, which corrects the reversed function type printed on p. 33. [Composite](Geometric/Composite.lean) compares the two triangles with the chosen fillers by strict uniqueness in the target. `Gray.interchange` identifies the two vertical composites of whiskerings as directed arrows. `Nerves.interchange` proves the same equality independently from ordinary components. These are strict equalities in this test. In general the [Gray interchanger](https://arxiv.org/pdf/1705.07442v5#page=34) supplies a homotopy.

## Scope

The comparison uses the local ordinary `Cat` structure with separate object and arrow universes. It leaves the comparison with other Lean category libraries open. No Reedy fibrancy theorem, general interpretation of identity types or relative function extensionality, or identification of strict uniqueness with internal contractibility is assumed here. These external computations supply comparisons needed for proof transfer. A direct transfer of arbitrary internal derivations still requires semantic soundness for their rules.

## Reproduction

With the pinned Lean toolchain, run from this directory.

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) imports `Geometric`, demonstrates ordinary applications including a functor over a 5-horn, and audits the namespace for dependencies outside `propext` and `Quot.sound`.
