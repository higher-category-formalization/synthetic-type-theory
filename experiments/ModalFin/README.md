# Flat objects and the category of finite pointed sets

[Research goals](../../research-goals.md)

The question here is whether a condition on objects preserves the arrows
needed for algebra. In the test model, the answer depends on **where the
condition is imposed**. A vertexwise condition preserves the entire
classifying diagram on the chosen objects. Requiring a natural
trivialization by a single finite object forces all arrows to be invertible.
A fold survives only the first test. The same construction retains a
nonconstant vertical loop at a finite pointed set.

The experiment uses Lean's standard library. Its presheaf calculations
work for bisimplicial sets without a fibrancy hypothesis. The comparison
with categories uses ordinary categories and a set-valued covariant family.
These bounds matter for interpreting the results.

## 1. Context actions and the interval

[Context](../../formalization/RezkExamples/ModalFin/Context.lean) uses pairs of monotone maps between finite
ordinals. Write $X_{n,m}$ for a cell in horizontal degree $n$ and vertical
degree $m$. A substitution is natural in both indices. For this experiment
the interval is the representable horizontal 1-simplex.

[Adjunction](../../formalization/RezkExamples/ModalFin/Adjunction.lean) and
[Components](../../formalization/RezkExamples/ModalFin/Components.lean) construct the following operations.

| Operation | Value at $(n,m)$ | Role |
| --- | --- | --- |
| $Q X$ | $X_{0,m}$ modulo horizontal connectedness | lock for $\flat$ |
| $\flat X$ | $X_{0,m}$ | lock for $\sharp$ |
| $\sharp X$ | $(X_{0,m})^{n+1}$ | arbitrary horizontal vertex assignments |

The quotient relation identifies any two horizontal vertices of a cell at
fixed vertical degree. [Locks](../../formalization/RezkExamples/ModalFin/Locks.lean) exhibits the transposes
$Q\dashv\flat\dashv\sharp$ for substitutions, including both inverse
laws and naturality in context and target. The two adjunctions separate
the roles of a modality on targets and its left adjoint on contexts.
`Mode.transpose` iterates them for arbitrary words. The generators
$\flat\Rightarrow 1\Rightarrow\sharp$ act contravariantly on locked
contexts by the quotient unit and the degeneracy from horizontal degree
zero. Keys for composite cells satisfy naturality, vertical composition,
horizontal composition and interchange. `Mode.Cell.key_pull` checks the
resulting substitution square for dependent predicates.

This is a word fragment of the calculus in
[MTT §§2,4](https://arxiv.org/pdf/2011.15021v3#page=14).
The generators and their composites are explicit. Quotienting mode words
by all the equations in the published mode theories, with strict choices
of representatives, remains open. $Q$ is an ordinary quotient. A derived
left adjoint on spaces would need additional work. In particular no
homotopy invariance or preservation of fibrancy of $Q$ is used here.

[Discrete](../../formalization/RezkExamples/ModalFin/Discrete.lean) proves that the horizontal vertices
of the interval give Bool, naturally in both directions. More strongly,
for every pair of bisimplicial sets $W,Y$, precomposition by projection

$$
  \mathrm{Sub}(W,\flat Y) \longrightarrow
  \mathrm{Sub}(W\times I,\flat Y)
$$

is invertible with inverse evaluation at zero. Horizontal naturality
first reduces a value to a vertex. Both endpoints of a generic interval
then have the same image in the flat target. This works at each vertical
stage. It specializes to constant Bool, Nat and every externally given
set, including the empty set. The conclusion uses the chosen geometric
operations. A claim about provability from an inductive declaration
alone would require a different argument. See
[GWB Axioms 6–7 and Corollary 3.20](https://arxiv.org/pdf/2407.09146v2#page=13).

### First review

An ordinary adjunction on substitutions does not give the whole
dependent elimination rule. For the finite object construction one needs
a specific dependent operation. The next test supplies it for subobjects.

## 2. Object predicates and full subcategories

[Full](../../formalization/RezkExamples/ModalFin/Full.lean) gives a predicate on $X$ as a proposition on
each cell stable under restriction. It has a comprehension with the
usual pairing and projection. From a predicate $P$ on $\flat X$ form

$$
  P^\sharp(x)=\prod_{r\in [n]} P(x|_r),\qquad x\in X_{n,m}.
$$

Here $x|_r$ is a **vertical simplex**. `Pred.byVertices_iff` gives the
dependent transposition for predicates along every $f:W\to X$.
`Pred.byVertices_pull` proves substitution stability as equality.
`Pred.full` gives explicit inverses on cells of any bidegree over
specified vertices, by projection and reconstruction of the proof.
For edges only the two endpoint conditions occur. Compare
[GWB Definition 7.5 and Lemma 7.6](https://arxiv.org/pdf/2407.09146v2#page=32).

[Diagram](../../formalization/RezkExamples/ModalFin/Diagram.lean) uses the following presentation of
[Rezk's classifying diagram, §3.5](https://arxiv.org/pdf/math/9811037#page=8).

$$
 W(C)_{n,m}=\mathrm{Fun}([n]\times\mathrm{Indisc}([m]),C).
$$

Each vertical arrow is invertible by `Grid.vertical`. Given an object
predicate $P$, apply the dependent operation to the vertical predicate
that every object in that vertical chain satisfies $P$. The resulting
subobject of $W(C)$ is isomorphic to $W(C|_P)$. The inverse maps
`includeGrid` and `restrictGrid` commute strictly with both simplicial
actions. The calculation uses no classification assumption. It works
also for non-skeletal categories.

[Naive](../../formalization/RezkExamples/ModalFin/Naive.lean) tests an alternative condition on a whole
grid. It asks for the mere existence of a natural isomorphism from a
constant grid on an object satisfying $P$. For an isomorphism-invariant
$P$, `naive_iff` identifies this with the vertex condition **together with
invertibility of all the maps**. The proof factors each map through
the constant object. Conversely the components out of $(0,0)$ supply a
trivialization when the maps are invertible. With $P$ finiteness this is
the obstruction in [GWB Definition 7.9](https://arxiv.org/pdf/2407.09146v2#page=33).
Truncation in this test is pointwise propositional existence of a
natural isomorphism. The proof does not identify an arbitrary model's
interpretation of internal truncation with that existence statement.

### Second review

Keeping the full vertical coordinate permits a stronger test than counting
arrows. It makes it possible to see automorphisms as vertical loops while
still testing the fixed-endpoint mapping space for discreteness.

## 3. Pointing, finiteness and comparison with ordinary mathematics

[Classifier](../../formalization/RezkExamples/ModalFin/Classifier.lean) starts with an ordinary category
of codes and a set-valued covariant family $F$. There are two additional,
independent inputs if the category is abstract.

* `Family.Directed` gives an inverse to the actual transport action
  $\mathrm{Hom}(A,B)\to(F(A)\to F(B))$ on set-valued codes.
* `Family.CoversFinite` asserts that every finite set at the specified
  fiber size is represented up to a bijection.

Pointing means taking the category of elements and finiteness means
mere existence of a bijection with some $\mathrm{Fin}(n)$.
[Points](../../formalization/RezkExamples/ModalFin/Points.lean) identifies diagrams of elements with
diagrams together with compatible points. Points over the initial
horizontal face extend uniquely over the whole grid. Reindexing along
a map moving the initial vertex acts by the corresponding transport.
`Points.endpoint` computes this value on a single arrow. Pointing and
cutting down to finite objects give the same condition in either order.
This part uses neither of the extra inputs.

[Mapping](../../formalization/RezkExamples/ModalFin/Mapping.lean) computes the mapping space with
constant endpoints in $W(C)$ at **every** vertical degree. A ladder
with constant sides has constant cross arrows by commutativity. Thus
projection to its bottom arrow is invertible and commutes with all
vertical restrictions. Under `Directed`, `Family.mapping` identifies
that space for finite pointed codes with the constant simplicial set
of functions preserving the point. Compare [GWB Lemma 7.10](https://arxiv.org/pdf/2407.09146v2#page=33).

[External](../../formalization/RezkExamples/ModalFin/External.lean) evaluates in the ordinary category of
all finite pointed sets at the fiber size. Identity and composition
are preserved. Full faithfulness needs only `Directed`. Essential
surjectivity needs only `CoversFinite`, since a bijection transports a
specified point back to the code. `Family.project` evaluates whole grids
naturally in both indices. `liftGrid` lifts a diagram after its object
codes and decoded arrows are specified. The concrete instance uses
Lean types and all functions, with decoding the identity. The cut and
the ordinary diagram then have strict inverse substitutions. No resizing
or simultaneous choice of codes is used.

[Examples](../../formalization/RezkExamples/ModalFin/Examples.lean) tests the two horizontal and vertical
features on the concrete instance.

* The pointed fold from a three-element to a two-element set maps both
  non-basepoints to the unique non-basepoint. The vertex restriction
  admits this edge and recovers its action. A natural trivialization of
  the grid would supply an inverse, contradicting the two distinct inputs.
* Swapping the non-basepoints at the three-element pointed set yields
  a vertical 1-simplex with the same endpoints. Its action sends 1 to 2.
  `swap_nondegenerate` rules out a vertical degeneracy of any vertex.

### The object space at every arity

[Permutation](../../formalization/RezkExamples/ModalFin/Permutation.lean)
and [Symmetry](../../formalization/RezkExamples/ModalFin/Symmetry.lean)
extend the swap calculation to the entire object space. Let $K$ be the
skeleton with objects $n$ represented by the pointed sets
$(\mathrm{Fin}(n+1),0)$. At every horizontal and vertical degree
the comparison has the form

$$
  (\flat W(K))_{h,m} \cong \coprod_{n:\mathbb N} (B\Sigma_n)_m.
$$

Each permutation acts on successor indices, fixing zero. Its inverse
on non-basepoints is recovered from the actual inverse of the pointed
map. `automorphisms`, `act_one`, `act_mul` and `act_inv` check the
group comparison, including at $n=0$.

An $m$-simplex of the group nerve has an arrow for each $i\leq j$,
with the identity and composition equations. In any flat grid, all
objects have the same arity by invertibility and the cardinality
argument in `same_arity`. The forward arrows give a group nerve simplex.
Conversely, let $s_i$ be its arrow from $0$ to $i$. All arrows of the
vertical grid are recovered as $s_j s_i^{-1}$. The choice of $0$ cancels
under **every** order map, including those moving the initial vertex.
The substitutions `realize` and `extract` are mutual inverses. This also
proves compatibility with the horizontal action.

Every nonidentity permutation gives a nondegenerate loop even after
mapping to the full diagram. In the group nerve a right homotopy
between two such arrows exists exactly when the permutations agree.
The fold is still an allowed horizontal edge in the full diagram,
as `fold_in_full` checks against the earlier example. It cannot occur
vertically or in the image of the flat counit.

The strict decomposition uses the skeleton. The full diagram contains
many isomorphic objects at each arity. The calculation here keeps their
actual based maps under inclusion. It leaves comparison through a Reedy
fibrant replacement and through the Mathlib classifying diagram to
separate arguments. The loops in [FinGeometry](../FinGeometry/README.md)
belong to a varying coefficient over the base, so their groups $A^n$
play a different role.

### Third review and scope

These checks support a decomposition of the proof obligations.

1. For a specified semantic model, compare its selected set-valued part
   of the spaces classifier with the ordinary code data above. Check the
   comparison of arrows with the action of the actual lift. Ordinary
   univalence alone only describes equivalences.
2. Recover the full object cut and the pointing calculation inside a
   modal calculus, including stability of the modal type and its
   eliminator at fibrant dependent displays. The presheaf adjunctions
   and proposition fragment here leave that problem open.
3. Compare the diagram presentation with the project's split Reedy
   interpretation and its completeness test. [Rezk Proposition 6.1](https://arxiv.org/pdf/math/9811037#page=14)
   gives the paper theorem for the classifying diagram. The Lean
   experiment proves the grid comparisons and the mapping calculation.
   It does not certify fibrancy, Segal completeness, the full higher
   spaces classifier or a translation from Rzk.
4. For Higher Algebra, track inert and active arrows under comparison
   and identify the induced functors in a cocartesian family. The test
   here treats the set-valued case of the action. A monoidal example
   with noninvertible vertical arrows in the fibers needs the further
   cocartesian theory. See [HA §2.0](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=169).

The horizontal interval here is simplicial. The proof uses no cubical
tiny interval, simplicial reflection, opposite or twisted-arrow modality.
Triangulated type theory supplies a candidate internal route to the
classifier. An external family with explicit assumptions already allows
the tests in this directory.

## Reproduce

From this directory with Lean 4.36.0, run

```sh
lake build
lake env lean Checks.lean
```

The checks print dependencies of the main results and inspect every
declaration under `ModalFin`, including private declarations. The
allowlist consists of `propext` and `Quot.sound`.

The canonical Lean sources for ModalFin now live in [formalization/RezkExamples](../../formalization/RezkExamples/). This experiment builds those same modules and retains its own checks.
