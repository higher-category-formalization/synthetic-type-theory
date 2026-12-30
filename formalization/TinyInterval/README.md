# The tiny interval and strict classifiers

This Lean package constructs two consecutive adjunctions on cubical
spaces. It uses only Lean's standard library. A space is a presheaf on
the product of two small sites. One has finite Boolean powers and all
monotone maps. The other has nonempty finite ordinals and monotone maps.
Values lie in an arbitrary Lean universe. Every map respects both sets
of substitutions.

## The adjunctions

In [Cubes](TinyInterval/Cubes.lean) the product with the interval is
computed pointwise. The interval is represented by the one-cube at
degree zero. A cell $P$ gains a final cube coordinate in $P^+$.
The two right adjoints have formulas

$$
 (PX)(Q)= X(Q^+),\qquad
 (RY)(Q)=\operatorname{Nat}(P(yQ),Y).
$$

Here $P$ denotes the power functor and $y$ is the Yoneda embedding.
The hom-set bijections for $(-)\times I\dashv P\dashv R$ are natural in
both variables. See [Adjunction](TinyInterval/Adjunction.lean) for
the second bijection, its counit and the representing property of
the interval. Representables are small, so $R$ preserves the universe
of values. The construction proves **external** adjunctions on strict
maps. Their intended use in a modal interpretation concerns flat
parameters, as in [GWB v2, Axiom 3 and Lemma 4.15](https://arxiv.org/pdf/2407.09146v2#page=12).

[Transpose](TinyInterval/Transpose.lean) iterates this construction.
Given a display $p:E\to P^n U$ and $A:X\to U$, a lift of $P^n A$
through $p$ corresponds to a lift of $\eta_U A$ through $R^n p$.
Both round trips are equalities of actual sections. For a subpresheaf
$\phi$ the transposed test at $x:yQ\to U$ checks all restrictions
of $P^n x$ against $\phi$. This gives the strict section criterion of
[LICS 2026, Lemma 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.52/LIPIcs.LICS.2026.52.pdf#page=10).
The test commutes with change of the code parameter. The theorem
`Test.transpose_as_lift` identifies it with the criterion given by
the preceding adjunction.

## What is classified

Fix any map $p:E\to U$. Each $A:X\to U$ codes the family pulled
back along $A$. All classification maps preserve this exact $A$.
The assumptions contain no assertion that every family is coded.
Universal properties of the classifiers here are bijections of strict
maps, and contractible lifting problems are modeled by unique solutions
in sets of cells.

| Result | Meaning |
| --- | --- |
| [classifyS](TinyInterval/Classifier/Spaces.lean) | Maps to $S(p)$ correspond to code families with a unique directed lift at every generalized input. This is the strict analogue of [GWB v2, Lemma 6.2](https://arxiv.org/pdf/2407.09146v2#page=27). |
| [Selected.selection](TinyInterval/Classifier/Selection.lean) | Unique choices compatible with restrictions give a single lifting map over an arbitrary parameter space $T$. Testing the converse on representables suffices. Choice extracts witnesses from existence in Lean. Uniqueness proves naturality. |
| [factors_Cat](TinyInterval/Classifier/Categories.lean) | Maps to $\mathrm{Cat}(p,F)$ select exactly the families satisfying the input fiber test $F$, relative inner horn filling, and coherent local lifting. The latter two tests use powers two and one. |
| [classifyCat](TinyInterval/Classifier/Categories.lean) | With the two extra hypotheses in `Geometry`, the classifying condition is equivalent to unrestricted cocartesian lifting. |
| [Selected.square](TinyInterval/Classifier/Varying.lean) | A varying system of local lifts yields an actual square of targets, with the four specified restrictions. |
| [includeS](TinyInterval/Classifier/Comparison.lean) | A strict covariant family satisfies the inner and unrestricted outer horn tests. If the fiber test accepts the generic such family, $S\to\mathrm{Cat}$ is defined over $U$. This step uses no local-to-global hypothesis. |

## Prescribed witnesses

[Relative](TinyInterval/Relative.lean) separates a strict predicate
φ on the powered universe from a display q over its accepted codes.
`Map.Trivial` means right lifting against every pointwise injection
between presheaves of the indicated sizes. It is preserved by base
change and by the iterated right adjoint. If q has this property,
`Test.coverage` extends any compatible transposed witness from a
subobject of X precisely when the ordinary name on X satisfies the
transposed test. The extended witness keeps the prescribed restriction
exactly. The statement allows multiple witnesses over one name.

[Labels](TinyInterval/Labels.lean) supplies an example. For an inhabited
set of labels the source display of lines in the vertex labeling
presheaf is trivial. The [boundary test](../../experiments/TinyInterval/BoundaryPilot.lean)
uses two different witnesses over the same name and extends them
over a vertical simplex. It also detects a failing ordinary name.

## Where geometry enters

The triangle is the retract of the square given by
$(i,j)\mapsto(i,i\wedge j)$. An element on it is a square fixed by
restriction along the retraction. In the inner horn test its bottom
and far edges are prescribed. In the outer horn test its bottom and
diagonal are prescribed. Local lifting tests outer horns over a base
triangle constant in the second coordinate. An unrestricted lift is
local by specialization. In the covariant case, contraction by
$(i,j,t)\mapsto(i\wedge t,j\wedge t)$ produces a unique square lift
from one initial element. Restriction gives the prescribed horn
filler, including for an unrestricted base triangle.

For the general category classifier the caller supplies the fiber
test, intended to express simpliciality and Rezk completeness. The
[LICS paper, Lemma 31 and Theorems 26 and 33](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.52/LIPIcs.LICS.2026.52.pdf#page=13)
motivates two further obligations. The strict analogues require
uniqueness of local lifts under the fiber and inner hypotheses,
and promotion of a local edge to a universal one in the presence of
coherent selection. For the latter, the map
$(s,r,t)\mapsto(r\vee t,s\wedge t)$ constructs the varying inputs in
the square argument.
The remaining argument needs control of compositions and vertical
equivalences. Both obligations are proved for the
[walking arrow](../../experiments/TinyInterval/WalkingPilot.lean).

[Ordered](TinyInterval/Ordered.lean) proves both obligations for maps
between cubical nerves of posets. `Ordered.classify p fiber X` gives
the classification for every X. `Ordered.cocartesian_iff` reduces
the condition to the given fiber test and existence of local lifts
at every generalized input. The order proves uniqueness of the
local lift. Comparing the two endpoints in the varying square
supplies the unrestricted outer filler. The
[diamond example](../../experiments/TinyInterval/DiamondPilot.lean)
shows why testing only the individual vertex requests fails.

[External selection](../Cocartesian/Cocartesian/Local.lean) also
quantifies over all $T$. There the edge lives in a simplicial set,
the definition uses the opposite projection and specifies the target,
and the local property is tested on vertices. Here the edge is a
cubical map, the source is fixed and every generalized restriction
passes the local test. A comparison would need to preserve products
with the interval, the pullback families and the mapping-space
universal properties. A quasicategorical theorem alone cannot supply
these strict hypotheses.

## Strict simplicial reflection

Open `TinyInterval.Reflection`. For coordinates i and j of a cell P,
the comparison sieve consists of substitutions f into P for which
i after f is at most j after f everywhere or the reverse inequality
holds everywhere. `Simplicial X` asks for unique extension of a compatible
family of X on each such sieve. This is a condition on strict maps of
presheaves. All simplex degrees and changes of degree are retained.

1. [Chains](TinyInterval/Chains.lean) identifies the sieve of probes
   through linearly ordered retracts with the maps whose cubical image
   is a chain. The projection to such an image fixes that image.
2. [ComparisonCover](TinyInterval/ComparisonCover.lean) proves
   `simplicial_iff`. A local object admits unique extension from the
   chain sieve. This suffices for each comparison sieve. Conversely,
   successive comparisons of all pairs of axes give the chain test.
3. [Reflection](TinyInterval/Reflection.lean) constructs `L X` in the
   same universe as X by taking compatible families twice. The first
   step gives separatedness and the second gives locality.
   `simplicial_L` and `reflect_into` give the universal property.
   `local_iff_inverse` characterizes when the unit is invertible.
4. [Shift](TinyInterval/Shift.lean) proves preservation of pullbacks
   and the terminal object. The pullback comparison is natural in maps
   of cospans and compatible with the unit.

The [examples of local objects](TinyInterval/ReflectedOrder.lean)
include the interval, ordered nerves, cubes at vertical degree zero
and the labeling presheaves used by the relative witness test. In the
[square test](../../experiments/TinyInterval/ReflectionPilot.lean)
the chain sieve lacks the generic square. Its reflection is isomorphic
to the represented square.

The construction gives a left exact reflection on strict presheaves.
Comparison with homotopy descent, preservation of the intended fibrant
displays, fibrant univalent universes and interpretation of flat
parameters remain open here. These are needed to apply this calculation
in a model of triangulated type theory.

## Checks

From this directory run `lake build` and `lake env lean Checks.lean`.
The audit traverses every declaration in the package. See the
[experimental tests](../../experiments/TinyInterval/README.md) for a
family that separates the two classifiers.
