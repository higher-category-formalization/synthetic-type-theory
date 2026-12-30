# RSTT design experiments

[Research goals](../research-goals.md) · [Lean libraries and build instructions](../formalization/README.md)

These experiments include standalone Lake packages, examples run from a library directory and historical tests. Follow the instructions in each directory. The generators in [Identity](Identity/), [OpenModels](OpenModels/), [Parameters](Parameters/) and [PointComparison](PointComparison/) require historical Git objects unavailable in this snapshot. Their recorded results describe earlier runs.

[MRsk](MRsk/README.md) records the identity excerpt reviews and the move to the [core package](../formalization/MRsk/README.md).

The [typed directed fragment](ModalSTT/README.md) derives naturality
and transfers equality of polymorphic operations. Its
[structured examples](ModalSTT/Structured.md) treat spaces with
distinguished points. The parallel tests cover
[local lift spaces](LocalLifts/README.md),
[marked evaluation](Straightening/README.md),
[Higher Algebra](HAComparison/README.md) and
[strict cubical reflection](TinyInterval/README.md).

[NaturalYoneda](NaturalYoneda/README.md) compares evaluation of an
arbitrary presheaf via the strict slice and via the point of the
classified representable. It includes the internal coefficient
calculation, the action on triangles and a separate core experiment.

The [relative](RelativeYoneda/README.md), [representable](RepresentableYoneda/README.md)
and [dependent](DependentTransfer/README.md) Yoneda pilots have moved into
[the formal libraries](../formalization/README.md#relative-and-dependent-yoneda).
[HigherFin](HigherFin/README.md) tests coefficients with nontrivial loops on
finite pointed sets. [RezkComparison](RezkComparison/README.md) compares
the finite inverse diagram with HCFP completeness and proves two forms of
RS 10.10. [DirectedTriangle](DirectedTriangle/README.md) proves the Segal
condition for the space classifier and compares its two-arrow action
with composition of functions.

[Split](Split/README.md) records the reviews for dependent products,
stable based J, the witness of RS 4.6 and the open Segal test.
[DerivationSoundness](DerivationSoundness/README.md) studies typed
coordinates and the ambiguity of intermediate types.
[GeometricDescent](GeometricDescent/README.md) connects the geometry
to both open arrows of 5.5. [UniverseExtension](UniverseExtension/README.md)
proves fibrancy of the codes of small Reedy families and constructs
an internal univalence witness for the split model.

The [Reedy pilot](Reedy/README.md) records three integration reviews and now tests [the formal libraries](../formalization/README.md#build-the-diagram-and-reedy-libraries). [AbstractSoundness](AbstractSoundness/README.md) constructs the source category with families and reads terms through a realization. [InternalUniverse](InternalUniverse/README.md) classifies small displays and studies the extension problem for fibrancy of codes.

The six Lean 4.36.0 samples below test the initial design independently of Foundation. The first four isolate design choices. The final two investigate a substitution problem in [RS v5, pp. 9–10](https://arxiv.org/pdf/1705.07442v5#page=9).

The separate [Ordinary experiment](Ordinary/README.md) imports Foundation's interval and tope rules. It checks left weakening, simultaneous substitution from (*), dependent context conversion and regularity with Figure 3. Run its checks from `Ordinary/`.

The [Extension experiment](Extension/README.md) tested Figure 4 and Theorem 4.1 in isolation. After integration, the package checks the public interface and proves the evaluation equations for both exchange maps.

The [Section 4 pilot](Section4/README.md) covers RS 4.2–4.5. The [shape-local comparison trial](PointOn/README.md) records the extra object rule used in 4.2. The [point comparison experiment](PointComparison/Evaluation.md) derives general shape-relative comparison from evaluation congruence, including its variable-only version.

The [identity experiment](Identity/README.md) compares two representations of J on complete copies of the core. The [semantic pilots](Semantics/identity.md) test relative soundness of restricted derivations, the effect of motive erasure, typed functions, reindexing and the interpretation of 4.6 and (4.7).

The [Segal pilot](Segal/README.md) checks 4.11–4.12, §5 and §6. The two tetrahedral horns, the classification of strict boundary fillers by paths, component exchange, naturality and the Gray interchanger are now in Foundation. The [graph interpretation](Semantics/graph.md) covers all current Foundation derivations, including ordinary λ. Its applications include both implications of 5.5.

The [simplicial comparison](Simplicial/README.md) identifies simplices, faces and horns at all degrees, compares the map of powers in (A.22) and tests the inverse on ordinary nerves. The [open model experiment](OpenModels/README.md) interprets C with type and family parameters and transfers 5.5 and 5.6 to ordinary Lean in discrete models.

The [simplicial family experiment](SimplicialModels/README.md) interprets a typed diagram fragment with an arbitrary bisimplicial carrier. The [weighted limit experiment](Weighted/README.md) proves the all-dimensional lifting comparisons in A.21–A.23. The [combined test](SimplicialModels/SimplicialModels/Transfer.lean) relates the interpretation of the restriction term to the lifting conditions on every inner horn.

The following three packages share the same concrete simplicial shapes.

- [SimplicialSound](SimplicialSound/README.md) interprets the 5.21 programs over a varying parameter context, checks their strict retraction and studies postcomposition with two independent type parameters.
- [Geometric](Geometric/README.md) compares actual shape maps with ordinal geometry. It derives unique fillers in all dimensions under a strict inverse hypothesis and recovers ordinary functors and natural transformations on nerves.
- [Comparison521](Comparison521/README.md) identifies these two constructions, including their action on fixed-boundary extensions, and checks postcomposition on directed diagrams.

The [parameter experiment](Parameters/README.md) adds open type symbols, a unary family and a small Tarski fragment on an independent copy. [The diagonal test](PointComparison/Diagonal.md) reduces admissibility of general shape-relative point comparison in A to one variable and then to the generic diagonal, with and without J.

| Module | Verified result | Scope |
| --- | --- | --- |
| [Binder](RSTT/Binder.lean) | Point and ordinary substitution compose. Ordinary composition under a point binder uses the mixed substitution law. | Scoped terms only, without mutually defined types. |
| [Derivation](RSTT/Derivation.lean) | A single indexed tree supports regularity and substitution by structural recursion, with a Nonempty wrapper. | A dependent family over a homogeneous context. |
| [Telescope](RSTT/Telescope.lean) | Separate contexts and suffixes support substitution under two dependent declarations and a general slot lemma. | Rule (*) is primitive. No admissibility or context formation theorem. |
| [Signature](RSTT/Signature.lean) | Substitution preserves entailment generically, including instances of totality and transitivity. | Constants and homogeneous binary relations, only a fragment of tope logic. |
| [Integrated](RSTT/Integrated.lean) | Every equality derivation in the fragment yields a valid context, a formed type, and both typings. A specific substitution cannot be lifted to the generic premise. | Mutual syntax, dependent telescopes, point conversion, (2.2), and primitive (*). |
| [Obstruction](RSTT/Obstruction.lean) | A closed substitution available after specialization has no uniform lift in this free signature. | An independent typing example with a fixed constant and a unary operation. |

## Reproducing the checks

Run both commands from this directory. Both passed with Lean 4.36.0.

```sh
lake build
lake env lean Checks.lean
```

The first command checks all six modules together through [RSTT.lean](RSTT.lean). The second runs [downstream checks](Checks.lean), including a substitution that changes the raw syntax of the suffix, terms, and result type. The 16 axiom reports list at most `propext` and `Quot.sound`. Primitive constructors such as `EqD.star` belong to the object calculus and do not appear as Lean axioms.

## Design implications

- Define point and term actions separately. The combined action and its composition law follow from the mixed law and the two composition laws without a new induction.
- Use `D : Judgment → Type` for inspectable trees and `Nonempty (D J)` for existence. Structural recursion compiled for the executable transformations. The signature sample uses `Prop` for entailment, so an algorithm that inspects tope evidence will need explicit data.
- Keep the base context and suffix separate. Recursion on the suffix length keeps `m + k` aligned with the scope of each declaration.
- Separate symbols from laws. Both the premise-free totality rule and the two-premise transitivity rule instantiate the same substitution theorem.

## Interaction of (2.2) and (*)

The [integrated experiment](RSTT/Integrated.lean) uses one point sort. A face labels variables by equality classes. Conversion compares raw types after replacing their points by these labels. The dependent family `G(p,x)` requires `x : F(p)`, and `c(p,x)` is a section of that family. Type annotations exercise mutual substitution in types and terms.

1. Take distinct points `s,t` equal on the ambient face, and a fresh point `u`. The ordinary context is `w : F(s), x : F(u), y : G(u,x)`.
2. Apply (2.2) to the annotated section `c(u,x)`. Both sides must type in the context specialized at `s`, with type `G(s,x)`. The right side uses `t`. The proof uses `WF.cross` to change context one declaration at a time, then converts the result type.
3. Apply (*) with `x := w` under the declaration of `y`, which becomes `y : G(s,w)`. Apply (*) again with `y := c(s,w)`. The test `taggedStep` uses an annotated replacement to catch missed substitutions that equal de Bruijn indices could conceal.

The structural proofs precede the definition of equality. `D.reindex` transports formation and typing. `Suffix.reindex` extends a typed substitution through an arbitrary dependent suffix. In the (*) case, `EqD.regular` first extracts regularity from the premise, recovers the valid prefix, then transports the resulting three local derivations. Neither equality rule takes its conclusion's regularity as input.

`Example.noLift` excludes every term of type `F(u)` over the original prefix `w : F(s)` in this fragment. Thus moving this substitution into the same premise of (2.2) fails. This leaves open whether (*) is admissible by another argument. The experiment follows the v5 reading with the same substitution applied to both sides. Full tope entailment, general judgmental type equality, extension boundaries and the semantics of these rules remain outside the experiment.
