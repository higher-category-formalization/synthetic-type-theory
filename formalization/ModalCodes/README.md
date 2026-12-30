# Open space codes and modal geometry

The library extends [ModalSpaces](../ModalSpaces/README.md). It uses the
chosen Reedy classifiers at the pinned versions of the project dependencies.
The Lean namespace is `RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes`.
The type of small fibers is in universe \(u\). The ordinary and space code
objects and their parameter contexts are in \(u+1\). The sizes of variables
and arrow declarations are independent of these levels.

## 1. Substitution changes the endpoints

[Codes](ModalCodes/Codes.lean) has positive and negative space variables.
An environment in \(X\) interprets the two kinds as maps \(X\to\mathcal S\)
and \(X^{op}\to\mathcal S\). The formation rule for a function code changes
the polarity of the domain and preserves that of the codomain. For instance,
\(A^- \to B^+\) is positive. Such a compound expression can itself replace
a positive variable. A negative variable can receive a function expression
with the two polarities exchanged.

The proofs of identity and composition use structural recursion. Interpretation
commutes with code substitution and arbitrary context maps. The positive
decoding `El` and the ordinary code obtained from a negative expression
by the opposite lock satisfy the same laws. Interpreting a negative
function expression uses the map \((X^{op})^{op}\to X\) with identity
components. Its naturality uses involutivity of ordinal reversal.

[Binder](ModalCodes/Binder.lean) tests a single dependent product with a
fresh family symbol. Write \(d\) for the interpretation of a negative code
\(D\) and \(I=\mathrm{lock}(d)\). The new symbol \(F\) denotes any map
\(X.\mathrm{El}(I)\to\mathcal S\). It can occur several times in the body
\(B\), with the polarity required by each function constructor. Thus
\(\prod_{x:I} B(F(x))\) can range over genuinely varying families.

A substitution gives expressions for the old names and a new body
expression \(T\) for the family symbol in the new extension. The old
expressions are weakened under the binder. `Product.compose` substitutes
into \(T\) at the extended scope. `Product.denote_subst` proves equality
of the resulting space codes with the interpretation obtained by assigning
the value of \(T\) to the old symbol. The explicit equality with \(d\) lets
both sides use exactly the same extension. `Product.denote_pull` covers
base change by any \(Y\to X\), using the chosen lift into the extension.
Decoding gives the actual ordinary dependent product in the split model.

[Edge](ModalCodes/Edge.lean) reuses the typed edge and function expressions
and the two propositional round trips of ModalSpaces. A substitution replaces
both endpoint expressions and every declared arrow or function by a term
at its new endpoints. `Edge.fixed` checks these endpoints against the
evaluated codes. `Edge.roundTrip` and `Edge.roundTrip_pull` prove equality
of the entire reindexed vertical homotopies. Neither round trip becomes a
judgmental equality of terms.

This syntax has a bounded scope. The single dependent binder is tested
separately from the recursively generated function expressions shared
with the edge language. There is no nested telescope of arbitrary
dependent declarations, no conversion checker and no claim about
all derivations of a universe extension of Foundation.

## 2. The twist on flat parameters

[Twist](ModalCodes/Twist.lean) uses HCFP's
`LeanFormalizations.Quasicategories.twistedArrowOrdinal`.
Their ordinal operator has blocks \((a,a^{op})\). Precomposing it by
ordinal reversal gives \(Q(a)=(a^{op},a)\), hence the endpoints
\(\mathrm{Tw}(X)\to X^{op}\) and \(\mathrm{Tw}(X)\to X\).
Reversing the entire doubled ordinal preserves \(Q(a)\) and exchanges
the blocks. This supplies a natural isomorphism
\(\mathrm{Tw}(X)\cong\mathrm{Tw}(X^{op})\) with identity components.
`swap_source` and `swap_target` compare both projections.

[Flat](ModalCodes/Flat.lean) defines \(\flat X\) to be the bisimplicial
presheaf constant in the horizontal direction with vertical column \(X_0\).
Evaluation at the horizontal identity simplex identifies
\(\flat(X^{\Delta[m]})\) with the constant presheaf on \(X_m\).
The comparison obtained in this way is an actual isomorphism of presheaves

\[
  \flat(X^{\Delta[2m+1]})
  \;\cong\;
  \flat(\mathrm{Tw}(X)^{\Delta[m]}).
\]

The forward map takes a parameterized simplex \(f\) to
\(\mathrm{Tw}(f)\) precomposed with the canonical simplex
\(\eta_m\) and the unchanged vertical parameter. The proof retains all
vertical operators, all simplex maps via \(Q\), postcomposition in \(X\)
and both endpoint restrictions. On the first block the resulting simplex
is reversed. The second block keeps its orientation.

There is a possible ambiguity in the opposite compatibility. On \(\Delta[1]\)
the swap preserves the underlying vertex of an identity. The twist of
the simplex reversal exchanges the two vertices. The maps differ, and
`edge_at_identities` shows that an edge in the twisted opposite of a
simplex between identity vertices forces those vertices to agree.
This rules out identifying these two maps in the example. It leaves the
intended reading of the additional modal clause open.

## 3. A flat index and the Reedy condition

[Products](ModalCodes/Products.lean) proves that every display over
\(\flat X\) has uniform lifts from the last horizontal endpoint. Indeed
every map \(W\times\Delta[k]\to\flat X\) is independent of the simplex
coordinate, even for a variable \(W\). The required lift repeats the
given element.

Consequently, for an arbitrary ordinary small code \(a\) on \(\flat X\)
and any \(g:\Gamma\to\flat X\), the code \(a[g]\) satisfies the
backward lifting test. Any space family over \(\Gamma.a[g]\) has a
space-valued dependent product with the expected ordinary code and
strict base change. Neither a choice of a reverse transport nor an
extra condition on \(a\) is needed. The map \(g\) is part of the data.
The construction supplies a counit \(\flat X\to X\) and does not assume
a map \(X\to\flat X\).

[Obstruction](ModalCodes/Obstruction.lean) tests the remaining model
condition. The codiscrete bisimplicial set on two vertices allows an
arbitrary label at each vertex of a rectangle. A horn filler can keep
all labels prescribed on its domain and choose zero elsewhere.
Horizontally constant replacement forces both horizontal ends of every
square to agree. A partial square constant on one side and varying on
the other side violates this requirement. This is a concrete reason to
treat the flat calculations as presheaf statements. [ReedyModal](../ReedyModal/README.md) constructs a separate fibrant
comparison and checks substitution for a fixed choice of resolution
and its reindexings.

The product rule, the twist and the calculation on parameters are usable
separately. A full internal proof would still need an interpretation of
composite locks and the modal rules, a comparison with the internal join
and the fibrant realization of the flat mapping object. These tests
neither assume a general closure of spaces under varying products nor
assert an internal straightening theorem.

## Reproduction

Run the following commands in this directory.

```sh
lake build
lake env lean -j1 Checks.lean
```

[Checks](Checks.lean) audits every declaration in the library namespace,
including private names, for dependence on axioms beyond the standard
three Lean axioms.
