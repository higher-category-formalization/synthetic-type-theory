# Space codes, variance and directed univalence

[Research goals](../../research-goals.md) · [Classifier](../../formalization/SpaceClassifier/)

This library uses the actual split Reedy model and its classifier
of small left fibrations. The namespace is
`RSTT.Simplicial.DirectedUniverse.Modal`. No change to Foundation is required.

## 1. Which domains admit a space-valued dependent product?

Let \(p:E\to B\) be a Reedy fibration. Write \(I\) for the horizontal
interval. The side condition `Backward p` requires a solution to every
square

\[
\begin{array}{ccc}
W &\longrightarrow&E\\
\downarrow\,(\mathrm{id},1)&&\downarrow\,p\\
W\times I&\longrightarrow&B
\end{array}
\]

for every bisimplicial parameter \(W\) in the ambient universe. This
quantifier includes the object of *all* arrows with specified endpoints.
A solution there gives a section which can be precomposed with any
parameter. The condition is stable under pullback and composition.

[Products](ModalSpaces/Products.lean) proves that if \(q:Y\to E\)
is Reedy left and \(p\) satisfies the side condition, then
\(\Pi_p q\) is Reedy left. There is no completeness assumption on
the base. Small presentations of \(p\) and \(q\) at Lean levels
\(v,w\) yield a classification of the product at \(\max(v,w)\).
This is the actual dependent product in the ambient slice.

* Reedy fibrancy follows from the existing theorem for dependent products.
* For each remaining left test, contract the horizontal simplex from its
  first vertex to the identity. The motion preserves the partial domain,
  consisting of the first vertex together with the vertical boundary.
* Lift that motion through \(p\) from its **last** end, starting with
  the tautological element over the whole rectangle. The lifted motion
  starts inside the partial domain of the section and stays there on
  the boundary. The existing relative transport lemma
  [Constant.slide](../../formalization/SpaceClassifier/DirectedTriangle/Constant.lean)
  then extends the section **forwards** in \(q\).

A fixed projection satisfies the side condition by keeping the index
fixed. The condition also allows an index supported only at 0, which
fails covariance over the interval. Conversely, the index supported
only at 1 is covariant and fails the side condition. Taking the empty
family over this last index produces the original
[nonclosure example](../../formalization/SpaceClassifier/DirectedUniverse/Variance.lean).
The condition is sufficient. No necessity statement about preservation
of *all* covariant families by this product functor is used.

## 2. Transport equivalences

For a left fibration \(p\), let \(P_i=B^I\times_{B,\mathrm{ev}_i}E\)
and \(e_i:E^I\to P_i\). The existing initial test makes \(e_0\)
a trivial Reedy fibration. Any section \(s\) gives actual forward
transport \(T=e_1s:P_0\to P_1\) over \(B^I\). The following three
conditions are equivalent.

1. `Backward p`.
2. \(e_1\) is a trivial Reedy fibration.
3. \(T\) is a levelwise weak equivalence.

[Transport](ModalSpaces/Transport.lean) and
[Criterion](ModalSpaces/Criterion.lean) prove the comparison, including
independence of the chosen forward lift. In (3) the map is over the
whole arrow object. This test makes no reduction to a list of vertex
checks.

Given a section \(r\) of \(e_1\), the candidate inverse is \(e_0r\).
The homotopy on \(P_1\) compares two lifts with the same initial data.
For the other composite take the forward lift \(\gamma(t)\). Use \(r\)
to lift *all* prefixes \(s\mapsto p\gamma(\min(t,s))\) ending at
\(\gamma(t)\). The bottom and left edges of the resulting square lie
over the same constant arrow and start at the same point. The initial
test therefore gives a vertical homotopy between their ends, precisely
the two values on \(P_0\). For the converse, \(e_1\) is a Reedy fibration
by the Leibniz power theorem applied to the other endpoint. Two out
of three now supplies its triviality.

## 3. A rule on the chosen codes

[Codes](ModalSpaces/Codes.lean) uses the two existing Tarski-style
classifiers. At fiber level `u`, the ordinary code object `Codes.U`
classifies presented small Reedy fibrations and `Spaces` classifies
presented small Reedy left fibrations. Both code objects are at
`u+1`. A term of the latter universe has a particular underlying
ordinary code given by `embed`, and decoding uses `Codes.el`.

For an ordinary code `a` in context X, let `Against a` mean that its
decoded display satisfies the backward lifting condition. Given
`Against a` and a space code `c` in X.a, the product is a space
code in X with the following equation on ordinary codes.

```lean
embed.comp (pi ha c) = Codes.pi (embed.comp c)
```

This statement keeps the chosen name. The proof transports lifting
solutions across the comparison on sections, using abstraction,
application, their inverse equations and naturality. The space code
then exists by the factorization theorem for `embed`. Cancellation
along the inclusion proves substitution stability of the code.
The term operations inherit the ordinary β and η equations and both
commute with substitution. These are equalities in Lean. The
experiment introduces no new kernel reduction rule.

## 4. One-arrow directed univalence

[Relative](ModalSpaces/Relative.lean) fixes both endpoint codes during
both vertical homotopies. A comparison of functions over the endpoints
comes from the existing relative action theorem. To recover the
comparison of arrows, factor the action through its vertical mapping
path object in the slice over the pair of endpoint codes. Its target
map is a trivial Reedy fibration by the equivalence theorem and the
fibrancy of the two displays. Lifts with a common target are
vertically homotopic over that target. Projection back to arrows
keeps the endpoint codes fixed.

[Syntax](ModalSpaces/Syntax.lean) tests the two operations on typed
expressions with freely declared variables between given space names.
The sorts are arrows in the space universe and functions on decoded
families. The two conversions have propositional round trips.
Substitution into expressions is simultaneous, respects identity and
composition and commutes with evaluation. The selected homotopies
commute with both expression substitution and reindexing of the
semantic context. In particular, the interpretation of the action
uses transport along the chosen generic lift. No assumption of directed
univalence is added to Lean.

The syntax tests a fragment of the interface. Its space labels are
external parameters assigned by an environment, and expression
substitution fixes the labels. The Π rule in §3 is a rule about
interpreted codes. A raw syntax with arbitrary code variables, El,
Π, dependent contexts, their conversions and a combined soundness
theorem for all RSTT derivations remains a separate extension.

## 5. Which modal rules would these results support?

[Gratzer, Weinberger and Buchholtz, §5.14(6), Corollary 5.15 and
Lemma 5.18](https://arxiv.org/pdf/2407.09146v2#page=25) discuss
the opposite variance of the product domain, including the case of a
flat index and a proof of the nondependent case.

[Opposite](ModalSpaces/Opposite.lean) uses horizontal ordinal reversal
as a context action. This preserves the Reedy horn tests and interchanges
the two horizontal endpoints. Consequently the opposite of every left
fibration satisfies the backward test. Classify the opposite of the
generic left fibration as an ordinary code once. Precomposition gives a
substitution-stable operation

```text
op Γ ⊢ A : Spaces      Γ, x : El(lock A) ⊢ B(x) : Spaces
--------------------------------------------------------
             Γ ⊢ Π x : El(lock A), B(x) : Spaces
```

The domain of this product is an ordinary code. Terms of A under the
lock and terms of the translated code correspond by explicit inverse
maps with β, η and base-change laws. The translated space variable passes
the variance check automatically. The codomain may depend on the
variable. The proof allows arbitrary bisimplicial
parameters in the given universe. It implements this semantic rule in
the split model. It leaves the typing and elimination rules for general
words of locks and the comparison with a dependent modal calculus open.
In particular, identifying `Backward` with a syntactic flat annotation
would require extra hypotheses.

The prototype of [their directed univalence theorem](https://arxiv.org/pdf/2407.09146v2#page=30)
uses the classifier already constructed in simplicial spaces. This
external use of the classifier needs no tiny interval or simplicial
reflection. A construction *inside* a modal theory from its primitive
axioms would need a separate derivation of the classifier and its
factorization principle. Introducing a complete modal calculus before
using the external comparison is therefore optional for this test.
For a domain which also decodes to a space, the transport criterion
of §2 gives an alternative test. A future modal syntax could first
expose the one opposite-domain rule and its base-change theorem, then
compare it with the more general modal dependent product.

[ReedyModal](../ReedyModal/README.md) supplies this backward operation
for arbitrary displays over a fibrant resolution of a flat parameter.
Its product rule also covers an open family after reindexing.

## Reproduction

Run in this directory with the pinned dependencies.

```sh
lake build
lake env lean -j1 Checks.lean
```

[Checks.lean](Checks.lean) audits all declarations in the library's
namespace, including private declarations, against the three standard
Lean axioms.
