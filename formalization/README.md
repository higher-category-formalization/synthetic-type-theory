# Lean formalization

This directory contains independent Lake packages in one Git repository. Run Lake from the package being developed. There is no repository-wide Lake project.

[Research goals](../research-goals.md) · [Experiments and reproducibility notes](../experiments/README.md)

## Build Foundation

[Foundation](Foundation/) contains the syntax and its metatheory. Its Lake package name is `TypeTheoryFoundation` and its Lean import is `Foundation`. It uses Lean 4.36.0 and the bundled standard library. With Elan installed, run these commands from the repository root.

```sh
cd formalization/Foundation
lake build
lake env lean Tests/Import.lean
```

Use `Base theory.bare n` for the original simplicial calculus. A parameterized base has type `Base ⟨theory, entries⟩ n`, with a separate `Language.Valid` derivation certifying the ordered declarations. The ordinary rules and §§3–9 work uniformly over these lists. Only the bare specialization is used by the original monic-display interpretation.

The default build includes `FoundationTests`. It checks downstream imports, structural transformations, the ordinary dependent core, interval rules, shapes, finite interpretations and axiom dependencies. Use `lake build Foundation` for the library alone.

| Import | Contents |
| --- | --- |
| `Foundation.RSTT` | Cube and tope judgments, simultaneous substitution, cut and shapes |
| `Foundation.RSTT.Ordinary` | Five judgments over any base theory, structural rules, Figures 3 and 4, based J, dependent pair elimination and currying |
| `Foundation.RSTT.Ordinary.Specialization` | [Ordered mixed arities](../experiments/Signatures/README.md), substitutions of type families, specialization of the last declaration and retraction |
| `Foundation.RSTT.Ordinary.SymbolEquality` | Reflection of generated base comparison by free symbols and the [diagonal test](../experiments/DiagonalBase/) |
| `Foundation.Semantics.Descent.Assignment` | Families over interpreted arity contexts, evaluation at a tuple, uniqueness and congruence |
| `Foundation.RSTT.Extension` | RS 4.1–4.5 with typed inverse maps, including the additional point comparison for 4.2 |
| `Foundation.RSTT.Identity` | Path induction, contractible total spaces and relative extensionality, including the converse in 4.11 and truncation in 4.12 |
| `Foundation.RSTT.Segal` | RS 5.1–5.22, including the horn criterion, function types, both tetrahedral horn retracts and classification of fixed-boundary fillers |
| `Foundation.RSTT.Functors` | RS §6, including component exchange for types and shapes, naturality, horizontal composition and the Gray interchanger |
| `Foundation.RSTT.Covariant` | RS §7 and §8 through 8.20, including directed lifts, dependent triangles, transport and representables |
| `Foundation.RSTT.Yoneda` | RS §9, including the dependent lemma and a direct proof via the connection over arbitrary bases |
| `Foundation.RSTT.Simplicial` | Strict interval, duality, simplices, boundaries, horns and examples |
| `Foundation.RSTT.Models.Shapes` | Abstract set-valued interpretations and soundness of inclusions |
| `Foundation.RSTT.Ordinary.Derived.Diagram` | Shape diagrams, local evaluation, branch computations and judgmental retracts |
| `Foundation.RSTT.Simplicial.TriangleRetract`, `Foundation.RSTT.Simplicial.PrismRetract` | RS 3.6–3.7, including the internal maps and retraction equations |
| `Foundation` | All imports above |
| `Foundation.RSTT.Models.Examples`, `Foundation.RSTT.Models.Horns`, `Foundation.RSTT.Models.Separation` | Optional finite countermodels and separation of faces |

The diagram retracts of RS 3.6–3.7 use local equality on overlaps. Their [downstream tests](Foundation/Tests/Section3.lean) check the maps and a pointwise reflexivity witness. Importing only `Foundation.RSTT.Simplicial` keeps the interval and shape library independent of ordinary typing.

See the [shape tests](Foundation/Tests/Shapes.lean), [ordinary tests](Foundation/Tests/Ordinary/) and [extension tests](Foundation/Tests/Extensions.lean) for downstream applications. Theorems 4.2–4.5 have [simplicial examples](Foundation/Tests/Section4.lean). The [Segal tests](Foundation/Tests/Segal.lean) exercise the horn criterion and products on open carriers, restrict the tetrahedron to a face and apply interchange to four variable paths. [Coherence](Foundation/Tests/Coherence.lean) checks the full boundary with three free paths. [Anodyne](Foundation/Tests/Anodyne.lean) checks 5.20 in both orders with explicit 4.6 hypotheses. [Tetrahedral](Foundation/Tests/Tetrahedral.lean) applies both cases of 5.21 and the equivalence in 5.22. [Functors](Foundation/Tests/Functors.lean) uses free transformations, computes their components and obtains the Gray interchanger with 5.6.

Foundation interprets the cube and tope layers in sets. A [separate experiment](../experiments/Semantics/graph.md) interprets an earlier version of the derivation family in discrete models using partial equivalence relations. It transfers the internal proofs of 3.6, 4.8(i) and 5.5 to ordinary Lean statements for these models. The [open family experiment](../experiments/OpenModels/README.md) transfers both product results of 5.6 with arbitrary external type parameters in discrete models. The [simplicial experiment](../experiments/Simplicial/README.md) compares the diagram restriction in 5.5 with (A.22) and recovers composition for ordinary nerves. The [simplicial family experiment](../experiments/SimplicialModels/README.md) now interprets the typed restriction term, and [weighted limits](../experiments/Weighted/README.md) give the corresponding A.21 equivalence of lifting tests. [OpenReedy](OpenReedy/) interprets every derivation over a valid finite list of dependent type declarations, including the empty list.

[Yoneda tests](Foundation/Tests/Yoneda.lean) use an arbitrary covariant fiber as a base,
check substitution in transport and in the inverse, and apply evaluation at an initial
element to a second family. The [Lifts](../experiments/Lifts/README.md) experiment
compares the initial-face display with (A.29). [NerveYoneda](../experiments/NerveYoneda/README.md)
and [LiftsComparison](../experiments/LiftsComparison/README.md) relate strict displays to
ordinary discrete opfibrations and natural transformations.
[YonedaComparison](../experiments/YonedaComparison/README.md) checks two shared proof
scripts and derives the ordinary Yoneda lemma for set-valued functors. This last
package contains a runnable Lean example and a dependency check for the two inverse laws.

The optional import `Foundation.Semantics` contains the classifying
category with families and the conditional soundness theorem for all
ordinary judgments. `Tests.Semantics` runs a separate audit allowing
classical choice. The original audit of `Foundation` keeps its
choice-free policy.

## Check the mRsk identity excerpt

[MRsk](MRsk/README.md) checks the UTF-8 excerpts of Δ¹, hom and id-hom
with one external type parameter and no extra postulates. The core
package depends only on Foundation. Run the following from the repository
root to build, compare the live files, exercise negative cases, audit
axioms and proof dependencies, and replay the modules through the kernel.

```sh
formalization/MRsk/verify.sh
```

[MRskTransfer](MRskTransfer/README.md) uses the same external revisions as
RezkGeometry. It interprets the verified section on every generalized
point and identifies the resulting HCFP vertex with the constant arrow.
The [independent consumer](../experiments/MRsk/MRskConsumer.lean) checks
the public statement and postcomposition. With the Reedy dependencies
available, run these commands from the repository root.

```sh
formalization/MRskTransfer/verify.sh
(cd experiments/MRsk && lake --wfail build)
```

## Build the diagram and Reedy libraries

Each row is a Lake package. Run `lake build` and `lake env lean Checks.lean` in the directory of the selected package. Lake builds the dependencies automatically. Run the audit separately for each import surface.

| Directory | Import | Verified scope |
| --- | --- | --- |
| [Diagrams](Diagrams/) | `Diagrams` | Bisimplicial diagrams, weighted limits, local universes, (A.22) and (A.29) |
| [Reedy](Reedy/) | `Reedy` | Mathlib and HCFP comparisons, closure under shape extensions, Segal and left fibration tests |
| [ReedyModel](ReedyModel/) | `ReedyModel` | Model structure, slice adjunction, split J, relative funext and internal equivalences |
| [TaggedFamilies](TaggedFamilies/) | `TaggedFamilies` | Constructor information over ordinary split Reedy displays |
| [OpenReedy](OpenReedy/) | `OpenReedy` | Assignments, arbitrary derivations, descent, realization and the semantic section for 4.6 |
| [SegalParameter](SegalParameter/) | `SegalParameter` | Local constructor equations used by both primitive proofs of 5.5 |
| [FreeSegal](FreeSegal/) | `FreeSegal` | HCFP criterion at a free X, actual lifts and paths in dependent transport |
| [FamilyTransfer](FamilyTransfer/) | `FamilyTransfer` | Ordinary nerves, transport, Yoneda programs and finite pointed sets |
| [CovariantTransfer](CovariantTransfer/) | `CovariantTransfer` | Reading of §8, external left fibrations, transport and local weak funext |
| [YonedaTransfer](YonedaTransfer/) | `YonedaTransfer` | Evaluation, inverse, both equivalences and naturality over probes |
| [YonedaGeometry](YonedaGeometry/) | `YonedaGeometry` | Fixed-source context, identity, evaluation on sections and local validity of 9.5 |
| [ArrowColumns](ArrowColumns/) | `ArrowColumns` | Comparison with HCFP fixed-source arrows, target and identity |
| [VerticalSlice](VerticalSlice/) | `VerticalSlice` | Vertical mapping spaces, evaluation and transfer along isomorphisms |
| [ReedyYoneda](ReedyYoneda/) | `ReedyYoneda` | Covariant Yoneda for HCFP, including the join evaluation |
| [RelativeYoneda](RelativeYoneda/README.md) | `RelativeYoneda` | Relative lifting and spaces of choices, finite dependent hypotheses and uniform weak funext |
| [RepresentableYoneda](RepresentableYoneda/README.md) | `RepresentableYoneda` | Ordered mapping spaces, §9.2 naturality and fully faithful contravariant Yoneda on components |
| [DependentTransfer](DependentTransfer/README.md) | `DependentTransfer` | Both internal proofs of §9.5 applied to the same external evaluation |
| [NerveReedy](NerveReedy/) | `NerveReedy` | Reedy fibrancy of ordinary nerves and the left fibration of elements |
| [OrdinarySlice](OrdinarySlice/) | `OrdinarySlice` | Compatibility of interpreted, geometric and ordinary evaluations |

Use `import Diagrams.Geometry` for the ordinary context over faces and
the two open arrows of 5.5. Run `lake env lean GeometryChecks.lean`
in Diagrams for the additional audit allowing classical choice.
Use `import ReedyModel.Evaluation` and open `RSTT.Simplicial.Split.Geometry`.
`Core.sound`, `Core.equations`, `Core.realization`, `Core.recover`,
`Core.substType` and `Core.substTerm` apply to the bare grammar.
The path choice preserves monic displays. This suffices for uniqueness
because the only source ground type is unit. `Core.represented` records
the resulting limitation on using such a type as a free parameter.
`Graph.equations` and `Graph.realization` expose the general construction
from a functional evaluation relation and its laws.
`Core.matchBoth` and `Core.criterion` use the two Foundation proofs
of Theorem 5.5 at any type expressible in this source.

Use `import OpenReedy` and open `RSTT.Simplicial.Split.Open` for
independent type parameters. Start with `Model.empty` and use
`Model.extend` for each split family. `Choices.split` describes all these
assignments. `sound`, `openType` and `openTerm` work in legal environments.
Use `Model.equations`, `Model.realization` and `Model.recover` at generic
contexts. `Model.relativeTerm_pull` and `Model.discharge46` handle an
explicit instance of RS 4.6.

Use `import FreeSegal` for the open comparison.
`RSTT.Simplicial.Split.FreeSegal.segalSpace` requires only Reedy
fibrancy. `Transport.mixed` and `PathTransfer.compositionLaw` start with
an internal covariance witness. The independent `FamilyTransfer`
package depends only on Foundation and Diagrams. Its strict comparisons
on ordinary nerves and its Yoneda computations have a separate scope.

Use `import ReedyYoneda` and open `RSTT.Simplicial.Split.External` for
external Yoneda. Given a complete
Segal space, a Reedy left fibration over it and a vertex, use
`Native.yonedaWeak` for the geometric weak equivalence of HCFP's
`covariantYonedaEvaluation`. Use `Native.yoneda` for its invertibility
in the Kan homotopy category. The fixed-source version
`Native.arrowWeak` only requires Reedy fibrancy of the base.
Use `import OrdinarySlice` for the comparison on ordinary nerves.

### Relative and dependent Yoneda

Open `RSTT.Simplicial.Split` after importing the desired package.
The checks follow proof bodies back to the internal proofs.

* `RelativeYoneda.arrow` and `RelativeYoneda.join` strengthen the two
  weak equivalences above to trivial Kan fibrations under the same hypotheses.
* `Representable.trivial` evaluates maps from the representable at a to the
  representable at b in the ordered mapping space from b to a.
  `Representable.fullyFaithful` gives the inverse on components.
* `External.DepTransfer.yoneda` and `External.DepTransfer.curriedYoneda`
  apply to any Reedy left fibration on the fixed-source arrow object
  of a Reedy fibrant base.

The [comparison with HCFP's Yoneda embedding](../experiments/YonedaBridge/)
identifies the maps on mapping spaces at each fixed pair of objects.
The [varying coefficients experiment](../experiments/FinGeometry/) uses
the join theorem with groupoids over finite pointed sets. The action of
the transposition on loops is nontrivial.

### Rezk types, the classifier of spaces and RS 10.10

Run `lake build` and `lake env lean Checks.lean` in each package.

| Import | Main result |
| --- | --- |
| [RezkComparison](RezkComparison/) | Internal isomorphisms and completeness, finite inverse diagrams, and independent synthetic and geometric proofs of 10.10 |
| [SpaceClassifier](SpaceClassifier/) | `RSTT.Simplicial.DirectedUniverse.Completeness.css` and `finite` for the classifier of small Reedy left fibrations |
| [RezkGeometry](RezkGeometry/) | `Classified.rezk_iff` compares the interpreted Rezk predicate with CSS, and `Classified.transfer` transports both synthetic implications of 10.10 |
| [RezkAxes](RezkAxes/) | Natural weak equivalences from both Kan axes of a groupoidal CSS to the diagonal |
| [RezkExamples](RezkExamples/) | Native HCFP inputs, the classifier, classifying diagrams, and both sizes of finite pointed sets |

Open `RSTT.Simplicial.Split` for `Classified` and `RezkExamples`.
For a Reedy fibrant HCFP object with proof `h`, use
`RezkExamples.comparison h` to test whether the free type is Rezk
at this assignment and `RezkExamples.theorem1010 h` for the transferred
characterization of discreteness. Both are equivalences of propositions.

### Spaces and the covariant Yoneda functor

The classifier of
small spaces and HCFP's category of spaces both live one level above
the spaces they classify.

| Import | Ordinary Lean use |
| --- | --- |
| [SpaceBridge](SpaceBridge/README.md) | `RSTT.Simplicial.SpaceBridge.spacesEquivalence` for the decoder, `genericFamilyAt` for pullbacks and `inducedEvaluation` for transport |
| [CoherentYoneda](CoherentYoneda/README.md) | `RSTT.YonedaBridge.covariantFullyFaithful` for a complete Segal space, `Pair.allTests` for its representables |
| [YonedaExamples](YonedaExamples/README.md) | `RSTT.YonedaBridge.Examples.action` computes the induced map using §9 from the interpreted Rezk hypothesis. Includes both presentations of finite pointed sets. |

Run `lake build` and `lake env lean -j1 Checks.lean` in each package.

### Twisted arrows and the transfer of Yoneda

For use in an ordinary Lean proof,
`import TwistedHCFP` and apply `RSTT.TwistedTransfer.fullyFaithful` to
a quasicategory. Use `covariantFF` for the opposite of the zero row of
a complete Segal space. This proof uses the interpreted §8 action and
§9 evaluation. Its [dependency tests](TwistedHCFP/Checks.lean) trace both
through the proof and exclude the earlier full faithfulness results.

| Package | Reusable result |
| --- | --- |
| [TwistedTransfer](TwistedTransfer/README.md) | Horizontal subdivision, the left fibration and its classified diagram |
| [GrothSyntax](GrothSyntax/README.md) | Open syntax for the universal family, total spaces and maps |
| [DiagramTransport](DiagramTransport/README.md) | Comparison between maps of diagrams and sections for arbitrary parameters |
| [GrothAction](GrothAction/README.md) | The same comparison via the §8 term in the original target |
| [HorizontalSections](HorizontalSections/README.md) | Identity evaluation through §9 and the two axes of the coherent nerve |
| [DiagramEndpoint](DiagramEndpoint/README.md) | Composite of the induced map, transport and identity evaluation |
| [HigherProbe](HigherProbe/README.md) | Directed examples with a prescribed Kan mapping space |
| [TwistedHCFP](TwistedHCFP/README.md) | The embedding, the induced map and its comparison with transferred evaluation |

Run `lake build` and `lake env lean -j1 Checks.lean` in the selected
package. TwistedHCFP uses the HCFP revisions pinned in its own
[manifest](TwistedHCFP/lake-manifest.json), with checkouts in
`../../.lake/groth` relative to the package. Use a separate worktree for
concurrent builds at different revisions to keep their local artifacts
independent.

### Modal geometry and variable diagrams

[ReedyModal](ReedyModal/README.md) models introduction and dependent
elimination for a flat lock. Use `Resolved.Rules.sound` in
`RSTT.Simplicial.DirectedUniverse.Modal` for the typed contextual rules
with semantic parameters. For the geometric comparison use
`RSTT.FlatComparison.ResolvedCore.exists_counit` from
[CoreComparison](CoreComparison/README.md). Its factorization identifies
the map to the equivalence core. For the finite pointed example, run `lake build +ModalFin` in RezkExamples.
`ModalFin.Symmetry.comparison` identifies the flat skeletal diagram with
the coproduct of the classifying spaces of the symmetric groups. The
[tests](../experiments/ModalFin/Checks.lean) check the action on loops.

[ModalSTT](ModalSTT/README.md) adds raw contexts, dependent declarations,
substitution and judgmental equality for the id and flat fragment.
Use `World.sound` for soundness of arbitrary derivations in a model of
the given signature. [FlatCriterion](FlatCriterion/README.md)
characterizes the absolute counit. [ModalUniverses](ModalUniverses/README.md)
compares the evaluated counit with interval nullity over any modal
context, checks two Tarski universes and realizes the parametricity
argument of GWB 7.2. Use `World.Detection.toLines_equiv` for the
internal comparison of predicates, `World.CodesModel.null_iff_space`
for unique refinement over the substituted lock and
`World.CodesModel.Varying.contractible` for polymorphic endomorphisms.
The directed extension derives the heterogeneous naturality square
by comparing two typed lifts. `World.CodesModel.Internal.square`
and `Internal.equality` transfer this proof and the resulting
identity of operations. See the [client examples](../experiments/ModalSTT/Examples.lean).
For arbitrary space-valued diagrams, `Diagrams.Internal.transfer`
compares functor arrows to internal dependent functions and
`Diagrams.Yoneda.native` transfers identity evaluation.
[SpaceFamilies](SpaceFamilies/README.md) compares varying covariance
witnesses and actual transport. Its `CategoryTest` imports Cocartesian.
For classification and extension alone import `SpaceFamilies.Coverage`.
The [typed experiments](../experiments/ModalSTT/README.md) record the
scope of these comparisons.

[NaturalYoneda](NaturalYoneda/README.md) treats the comparison in both
variables, density and restriction along the actual classified embedding.
[NormalizedYoneda](NormalizedYoneda/README.md) gives a single comparison
over the product and computes it up to homotopy at the literal identity.
Use `RSTT.NormalizedYoneda.yoneda` for all its conclusions together.
[Cocartesian](Cocartesian/README.md) proves a criterion for cocartesian
fibrations and constructs the total category of a diagram in dual form.
[LocalLifts](LocalLifts/README.md) constructs the simplicial space
of witnesses over a request. For one input, an inner fibration
and a single witness suffice for Kan fibrancy and contractibility.
[OppositeCode](OppositeCode/README.md) accepts a covariant diagram with
values in the quasicategory of small quasicategories.
[Straightening](Straightening/README.md) constructs a classifier in
the other direction, compares the two marked projections by strong
homotopies, and computes the derived mapping-space comparison on
simplicial families. Use `exists_comparison_iff` for the size condition
and `Canonical.inputMapping_weak` for maps of the original projections
in `RSTT.Grothendieck.Straightening`. `Canonical.inputMapping_fiber`
computes the action of the derived comparison at a vertex for all
simplicial parameters.

### The category universe and straightening

[Straightening](Straightening/README.md) proves the equivalence of
quasicategories for every small simplicial set B. Use
`straightening_equivalence` for the two composites, `marked_unstraighten`
for naturality with respect to literal marked pullback and
`baseAction_comp` for composition with moving base maps.
[HornLifts](HornLifts/README.md) identifies coherent local lifts with
the external condition, describes the subcategory of preserving maps
and computes transport for the output of unstraightening.

[CubicalReflection](CubicalReflection/README.md) gives a relative tiny
interval test on arbitrary inner fibrations and a homotopically left
exact reflection. [CategoryUniverse](CategoryUniverse/README.md)
constructs the internal Rezk type and universal display, proves directed
univalence, and compares the internal and external classifications.
Its `ReedyTotal.output_comparison` compares the actual total objects
over a quasicategory.

[TinyInterval](TinyInterval/README.md) transfers extension problems
with prescribed witnesses across finite interval powers. It also
constructs left exact simplicial reflection on strict presheaves.
[HAComparison](HAComparison/README.md) uses Higher Algebra to verify
both decorated operator nerves of [FinLifts](../experiments/FinLifts/).
See `RSTT.HAComparison.isOperad`, `Operations.comparison_project`
and `cocartesian_iff` for the three comparisons.

Build and audit each package as above. NaturalYoneda and OppositeCode share the TwistedHCFP
checkout. OppositeCode recompiles the sources of Cocartesian into its own
build directory against that revision. Cocartesian itself and
CoreComparison use the other HCFP revision in `../../.lake/packages`.
Avoid concurrent builds of shared local packages against different revisions.
HAComparison uses a third HTT revision through its own manifest and
`../../.lake/ha`. Follow its [build instructions](HAComparison/README.md#build-and-check)
when sharing local path dependencies.

### Further comparisons

Use `import ReedyModel.Parameter.Scheme` and open
`RSTT.Simplicial.Split.Parameter` for transfer at an arbitrary Reedy
fibrant E. `Passage.Source.transfer55` reads the uniform proof at four
derived rules whose expansion is checked against the Foundation pair.
It does not require an interpreter for arbitrary syntax with an extra
type symbol. See the [Lean examples](../experiments/ParameterTransfer/ParameterTransfer/Use.lean).
Import `ReedyModel.Parameter.CovarianceStages` for the covariance
predicate at any stage. External checkouts are shared under the ignored root `.lake/packages` by Reedy, ReedyModel and the [pilot](../experiments/Reedy/). Foundation, Diagrams and FamilyTransfer build without this directory.

## Package boundaries

Add a package when there is a concrete development that benefits from an independent build or a different set of dependencies. The table includes planned packages for Rzk, Transfer and other theories.

| Package | Responsibility | Expected dependencies |
| --- | --- | --- |
| Foundation | RSTT judgments, structural metatheory, abstract interpretations, and soundness relative to a model | Lean and Std |
| Rzk | Declarative Rzk calculi, translations, and conservativity results | Foundation |
| MRsk | Elaboration, certificate replay and RSTT derivations for the identity excerpt | Foundation |
| MRskTransfer | Interpretation of the checked line and the HCFP fixed-source point | MRsk and RezkGeometry |
| Diagrams | Shapes, simplicial geometry and split displays | Foundation |
| Reedy | Closure of display maps and external characterizations | Diagrams, Mathlib, selected modules from lean-formalizations |
| ReedyModel | Split interpretation, model structure and homotopy pullback comparisons | Reedy and HTT |
| TaggedFamilies and OpenReedy | Determinacy and interpretation with dependent declarations | ReedyModel |
| SegalParameter and FreeSegal | Comparisons between interpreted predicates, transport and external geometry | ReedyModel, then OpenReedy |
| FamilyTransfer | Strict transport and Yoneda comparisons | Diagrams and Foundation |
| RezkComparison | RS §10 and finite lifting tests | ReedyModel |
| SpaceClassifier and RezkAxes | Universe of spaces and comparison of groupoidal CSS with spaces | RezkComparison |
| RezkGeometry | Interpretation of the predicates and their transfer | RezkComparison and RelativeYoneda |
| RezkExamples | Concrete applications of the interpretation | RezkGeometry, SpaceClassifier and FamilyTransfer |
| SpaceBridge | Small left fibrations, comparison with HCFP spaces and transport | SpaceClassifier, RezkAxes and RepresentableYoneda |
| CoherentYoneda | Classifying Hom, currying and comparison with transferred evaluation | SpaceBridge |
| YonedaExamples | Applications of the Rezk hypothesis and §9 | CoherentYoneda and RezkExamples |
| TwistedTransfer | Horizontal twisted arrows and their classification | YonedaExamples |
| GrothSyntax | Free type symbols for the universal family | SpaceBridge |
| DiagramTransport | Comparing transport on transformations | CoherentYoneda |
| GrothAction | Evaluation of §8 on a space of sections | GrothSyntax and DiagramTransport |
| HorizontalSections | Transfer to the literal identity section | DiagramTransport |
| DiagramEndpoint | Restriction and the enriched unit computation | CoherentYoneda |
| HigherProbe | Loop groups of arrows under fully faithful functors | YonedaExamples |
| TwistedHCFP | Twisted-arrow comparison and Yoneda full faithfulness | TwistedTransfer, HorizontalSections, DiagramEndpoint, HigherProbe, GrothAction and HCFP |
| NaturalYoneda | Yoneda in both variables, density and free cocompletion | TwistedHCFP and HCFP |
| NormalizedYoneda | Two-variable Yoneda and identity evaluation | NaturalYoneda and HCFP |
| Cocartesian | Families of local lifts and the marked Grothendieck construction | HCFP |
| LocalLifts | Witness spaces, relative extension and the external fibration test | Cocartesian |
| HAComparison | Decorated ∞-operads, their operation spaces and maps | FinLifts and Higher Algebra |
| OppositeCode | Covariant input for the Grothendieck construction | Cocartesian sources and newer HCFP |
| Straightening | Equivalence of quasicategories, derived mapping spaces and marked base change | OppositeCode |
| HornLifts | Dependent horns, coherent choices, preserving diagrams and transport | Straightening and local sources of LocalLifts |
| CubicalReflection | Relative tiny transpose and derived simplicial reflection | HornLifts and TinyInterval |
| CategoryUniverse | Internal category universe and comparisons with the marked equivalence | CubicalReflection, Diagrams and the split-model sources |
| Multimodal | Annotated variables, keys, locks and substitution | Lean |
| TinyInterval | Strict cubical adjunctions, classifiers, relative extension and reflection | Lean |
| ModalSpaces | Variance, products of left fibrations and transport | SpaceClassifier |
| ModalCodes | Substitution in open space codes and flat presheaves | ModalSpaces |
| ReedyModal | Fibrant flat displays, elimination, products and directed parametricity | ModalCodes |
| CoreComparison | Flat counit and the equivalence core of a complete Segal space | SpaceBridge and ReedyModal |
| ModalSTT | Typed flat calculus, Reedy interpretations and the evaluated counit | CoreComparison and Multimodal |
| FlatCriterion | Absolute flat, interval nullity and RS discreteness | CoreComparison and RezkGeometry |
| ModalUniverses | Typed lifts, naturality, covariant Yoneda and Rezk category codes | ModalSTT and FlatCriterion |
| SpaceFamilies | Classification with witnesses and the limits of strict tininess | GrothSyntax and Cocartesian |
| Modal and Triangulated | Separate presentations of modal simplicial and triangulated type theories | Share definitions only where the judgments and laws agree |

Keep the dependency direction explicit. Foundation should build without a concrete model, an elaborator, or a checkout of HTT. The Reedy packages supply geometric results needed to establish that a particular interpretation satisfies the rules of the type theory. Transfer relates the interpreted objects and maps to the chosen presentation of ∞-categories. For example, comparing interpreted Rezk types with complete Segal spaces belongs in Transfer.

If a target such as Higher Topos Theory (HTT) or Higher Algebra (HA) brings in substantial additional dependencies, put that integration in a separate downstream package. This keeps comparisons that only need the shared library independently buildable.

## External dependencies

1. **Start with the mathematical requirement.** Identify the needed declaration and its hypotheses. Check the current upstream source and the revision used by the intended consumer. Look for existing results in [Mathlib](https://github.com/leanprover-community/mathlib4), [lean-formalizations](https://github.com/higher-category-formalization/lean-formalizations), and [HTT](https://github.com/higher-category-formalization/higher-topos-theory). The first integrations use Reedy fibrations and Leibniz cotensors.
2. **Choose compatible revisions at integration time.** Inspect the consumer's `lean-toolchain`, Lake configuration, and manifest together. A shared library's default branch can use a different Lean or Mathlib version from the one selected by HTT. Check the exact imports and theorem statements in a small experiment before adopting a revision.
3. **Make builds reproducible.** Use relative path dependencies for sibling packages and pin external Git dependencies to tested commits. Track each package's `lean-toolchain`, Lake configuration, and `lake-manifest.json`. Keep machine-specific paths and external working checkouts out of committed configurations.
4. **Limit build costs.** Import the specific modules used by a proof. Reuse cached artifacts only when the toolchain, sources, dependencies, and build settings match. Lake's `.lake/` directory is ignored throughout the repository.
5. **Update deliberately.** Test upgrades separately from mathematical changes. Rebuild affected packages and their downstream consumers with a compatible toolchain, rerun import checks, and review manifest changes. An upstream change need not trigger an immediate local upgrade.

See [experiments](../experiments/) for exploratory checks and historical examples.
