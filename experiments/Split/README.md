# Split Reedy semantics experiments

The [research objectives](../../research-goals.md) require an interpretation
which works with arbitrary families and can be tested against mathematical
libraries. We use Lean 4.36.0 and the pins of [ReedyModel](../../formalization/ReedyModel).
Run `lake build` and `lake env lean Checks.lean` here.

## Stage 1. Dependent products

The HTT existence proof supplies one model with levelwise weak equivalences.
We retain that equation, apply right properness for diagram models and use
right properness of Kan–Quillen. All classes in `Compatible` refer to that
same model. No instance is installed globally.

Two complementary constructions serve different clients.

* For the native Mathlib category, transport the slice adjunction across
  currying and a universe lift of the product site. This reuses
  [HCFP's presheaf construction](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/PresheafSlicePullback.lean#L55).
* For the split interpretation, compute the dependent product of q along p
  explicitly on `Double`. A cell over b chooses values on every restriction
  and every element of the matching fiber of p. Naturality in both directions
  makes these data a section. The two transposes are inverse. Their naturality
  is base change in the form used at a named display.

For a lifting square against the dependent product, transpose to a lifting
square against q. The left map is pulled back along the pulled-back p. Monos
are stable under pullback. For trivial monos use right properness along
fibrations. This proves `dependent_fib` when both inputs are fibrations and
`dependent_triv` for any p when q is trivial. The proofs work at every
common ambient level. The native slice adjunction and this explicit
presentation have separate proofs. No identification of chosen right
adjoints is needed here.

### Review

Keep the explicit presentation. It gives direct computational control
of names, paired sections and their behavior under substitution. In
particular `encode` parameterizes an entire dependent family over the
extended context using only the two displays. The coordinate changes
`pack` and `unpack` are inverse on the nose as maps. Both dependent
products and dependent sums use these parameters. Next build the CwF
and check that generic path elimination uses exactly this representation.

## Stage 2. Identity elimination and weak relative funext

The split CwF has arbitrary bisimplicial contexts. A type over X is a
display p : E → B with a Reedy fibration proof, together with a name
X → B. Context extension computes the pullback. Terms carry their
display. Equalities of terms are proved in Lean, with transports along
type equalities when necessary. Local universes need no internal universe
or chosen bound on all the displays.

### Based path induction

Factor the diagonal of each display once, writing H for the path object.
The endpoints map is a fibration and its composite with either projection
is acyclic. Only the first is needed. For a : X → E, the inclusion of
reflexivity in the based path space over X is a section of a trivial
fibration. It is a mono and a weak equivalence. This proves a lifting
property against every possible display of a motive.

Fix the display of the motive. A dependent product classifies the entire
map naming that motive on the based space. Pulling the motive display
back along evaluation at reflexivity then classifies the base term as
well. Solve this **one** lifting problem over `Cases`. The resulting
`Solution` pulls back to every tuple, so the argument does not need
functorial choices of fillers. We check the two-variable context against
the based space in both directions and prove β and substitution for the
double lambda of Foundation. This is the local universes construction
of [Lumsdaine and Warren](https://arxiv.org/abs/1411.1736), specialized
to based J. The motive is available as an input.

### Contractibility and RS 4.6

* `Cones` gives the actual Σ of a center and the Π of paths out of it.
  Packing and unpacking are inverse. The path object used here can be
  any valid choice for the display, independently of its name.
* `Criterion` pulls that very path object back to the named family.
  Pullback pasting shows that the based projection stays trivial.
  Consequently having an internal contraction is equivalent to the
  **named projection** being a trivial Reedy fibration.
* `Localized` transfers a lifting square for extensions to a square
  for the pulled-back family. This step matters when the display has
  noncontractible fibers outside the family. Apply the Leibniz theorem
  there and then the contraction criterion for the extension.
* `Universal` classifies the boundary and a contraction of the family.
  Choose a contraction of the extension once at these parameters. Apply
  it under the input variable, then use Π introduction. The resulting
  arrow has domain the empty-boundary shape product of the pointwise
  contraction predicate, exactly the form used in
  [Relative.lean](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derived/Identity/Relative.lean).
  `Stable` treats the change of name of the input under substitution.

### Review

Keep both the uncurried operations and their internal forms. Choosing
a fresh witness in each context would have sufficed for mere existence,
but would leave substitution of the witness open. The model now gives
terms for J and 4.6 with substitution equations. This solves the
geometric problem at these type formers. A statement about an arbitrary
derivation still needs coherent interpretation of its input judgments.
In particular a raw application has no annotation for its domain.
The next test compares an open equivalence with a weak equivalence of
total objects and checks how much of descent follows from geometry.

## Stage 3. Open equivalences and the Segal test

Fix displays and names for A and B over an arbitrary context X. A
function is read through its body over X.A. The path object is fixed
at the display of B. We also choose paths for the display of the
homotopy fiber. The proof works for any valid choices.

1. `Fibers` constructs the literal Σ x, Id(f x,y) over X.B.
   Its total object is isomorphic to the based path object pulled
   back along the body of f. The inclusion by reflexivity followed
   by the projection to X.B gives the total map of f.
2. Reflexivity is a weak equivalence since the based projection
   is trivial. The homotopy fiber projection is a fibration. Two
   out of three and the contraction criterion now identify the
   existence of an internal Π of contractions with levelwise weak
   equivalence of the total map. This proof never assumes that f
   itself is a fibration.
3. `Extend` and `Trivial` prove stronger relative results. When f
   is a weak equivalence the projection of its *witness type* is a
   trivial fibration. This permits extension of previously specified
   proofs along monos, a useful input to equivalence extension for
   universe codes.
4. `Restriction` uses the actual empty-boundary extension displays
   for diagrams on the larger shape and on the subshape. For the
   restriction function, the total map is itself a fibration.
   `open_test` detects its triviality in any context. At the terminal
   context with arbitrary Reedy fibrant input E, the two total
   objects identify with the powers of E. An arrow isomorphism and
   the HCFP comparison give `transfer55`.

### Review

The right-hand side of 5.5 is now a concrete semantic expression.
This closes the comparison with HCFP at that expression, including
the previously missing homotopy fiber and contraction steps.
The [geometry of descent](../GeometricDescent/README.md) supplies
the realization and the two classifier comparisons for the current
unit-generated grammar. The [parameter pilot](../ParameterTransfer/README.md)
checks a separate interpretation at derived rules with an arbitrary
external input. This distinction matters because the concrete proof
of uniqueness in the first approach does not extend to such inputs.
