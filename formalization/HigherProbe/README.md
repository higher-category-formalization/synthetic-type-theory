# A mapping space with a nontrivial loop

Run `lake build` and `lake env lean -j1 Checks.lean`. The only direct Lake
dependency is [YonedaExamples](../../formalization/YonedaExamples/). This
package uses the universe convention of `RSTT.YonedaBridge.U`. There is no
dependency on the separate operator examples.

## A test for an embedding

```lean
import HigherProbe

open CategoryTheory HigherToposTheory RSTT.HigherProbe RSTT.YonedaBridge

example {B : SSet.{1}} [B.Quasicategory] {F : U.obj exampleShape ⟶ B}
    (h : SimplicialMap.IsFullyFaithful F) :
    HasLoop (rightMappingSpace (F.app _ left) (F.app _ right)) := detect h
```

The small quasicategory `exampleShape` has two objects. Its forward
mapping space has one connected component and fundamental group of
order two. The reverse mapping space is empty. Thus the loop in this
test belongs to an arrow between different objects. Seeing only the
isomorphism classes of arrows would miss it.

For the same F and h, `orderTwo_image h` tests the actual map
`rightMappingSpaceMap F left right`. In the target fundamental groupoid
the image of `generator` is distinct from the identity and its square is
the identity. The corollary `detect h` packages this as an existence
statement. The argument accepts any proof of full faithfulness and can
therefore be used with a Yoneda functor constructed by Proof Transfer.

## Construction and comparison

* Given a small Kan complex K, `A K` is the coherent nerve of HCFP's
  simplicial walking arrow. Its forward Hom is K, its two endomorphism
  objects are terminal and its reverse Hom is initial. The proof of
  `localKan` treats the empty Hom by exhibiting a vertex of every horn.
  `quasi` then applies the simplicial nerve theorem.
* `identify` uses the strict right mapping space comparison for a
  coherent nerve (HTT 2.2.2.13). The resulting simplicial set is the
  Q-singular complex of K. The mate of HCFP's projection from
  Q-realization gives a geometric weak equivalence to it from K.
  `comparison_weak` therefore identifies K with the forward right mapping
  space up to geometric weak equivalence.
* For a fully faithful F on the lifted source, `sendTo K F` composes
  the lifted comparison with the universe isomorphism and the induced map
  on right mapping spaces. `sendTo_weak` proves it is a geometric weak
  equivalence for arbitrary K. `noReverse_image` excludes a reverse edge
  by applying a homotopy inverse to the map on the reverse mapping space.
* `onPaths` is the equivalence of fundamental groupoids induced by the
  actual map on right mapping spaces. `pathsLarge` accounts for universe
  change via `homotopyCategoryULiftEquivalence`, `rightMappingSpaceIso`
  and `YonedaBridge.liftRight`. These comparisons yield `imagePaths`.
* For any group G in `Type u`, `Group.BG G` is the nerve of a one-object
  groupoid with endomorphism group G. `AsSmall` aligns the object and
  morphism universes for `nerveFunctorCompHoFunctorIso`. The result
  `Group.connected` expresses that there is just one isomorphism class in
  the fundamental groupoid of the forward mapping space.
  `Group.loops` and `Group.imageLoops` identify the endomorphism monoids at
  the chosen arrow and its image with G by multiplicative equivalences.
  `Group.imageLoops_map` states that these identifications commute with
  the map induced by F. For the test case use the transposition in the
  permutation group of a two-element set.

## Scope and verification

Full faithfulness is an explicit hypothesis. The test gives a consequence
of a proof of full faithfulness. It does not prove full faithfulness of a
particular Yoneda embedding. The weak equivalence works in all homotopy
degrees, while the explicit group calculation here concerns degree one.
A comparison with synthetic path constructors and a test detecting a
specified higher homotopy class remain separate tasks.

[Checks.lean](Checks.lean) checks the usage example, audits all declarations
in this package against the usual Lean three axioms, and follows selected
dependencies through HCFP and LeanFormalizations. Its exclusions cover the
existing external Yoneda full faithfulness theorem, selected corollaries and
earlier RSTT proofs using those results. A separate check is needed for the
argument h supplied by an application.
