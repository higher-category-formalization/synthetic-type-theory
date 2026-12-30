# The space of choices with the global square test

Fix X : U₁, A : X → U₀. For a line u : I → X put
S(u) = Π i, A(u(i)). For a square z write b(z) for its bottom
line, and ρ(z,g) for [restriction with g fixed](../FixedEdge/)
between the dependent sections on the associated triangle and
the outer horn. Use the predicate

    G(u,f) = Π z:I²→X, Π e:u=b(z), isEquiv(ρ(z, transport S e f)).

Thus a witness concerns **all** base squares, with an arbitrary
identification between the specified line and their first edge.
The selection space is

    Π u:I→X, Π x:A(u(0)), Σ f:S(u), (f(0)=x) × G(u,f).

[GlobalAt](../../formalization/FlatParameters/FlatParameters/GlobalAt.lean)
proves this equivalent to `Categories.coherent X A` in the object
calculus assuming pointwise Rezk and innerness on triangles. The
global target does not contain a local selection as extra input.
The closed rule and its specialization to an open family use no
external classifiers. Neither assumes a preexisting choice of lifts.

## Stages

* [GlobalChoice](../GlobalChoice/) needs two proposition-valued
  predicates, a repeated-line comparison, and a promotion operation.
  The global predicate is one universe larger than the local one.
* We establish propositionhood by contractibility of the fibers
  of the restriction map and dependent function extensionality.
  For the repeated line, use the reverse comparison in FixedEdge
  with its own equivalence predicate as the label. This gives the
  raw local-edge condition after beta conversion.
* The forward comparison uses [PromotionTheorem](../PromotionTheorem/).
  An automatic conversion of the resulting large expressions
  exhausted the pilot memory budget. The integrated beta proof
  instead identifies the common expression `TT.hasLocal` on the
  composite family, contracting the three applications explicitly.
* [Examples.lean](Examples.lean) checks open and closed uses and
  follows proof bodies, including opaque ones. The two pilot audits
  visited 7717 and 7728 declarations. Run the file with
  `lake env lean -j1 ../../experiments/GlobalHorn/Examples.lean`
  from formalization/FlatParameters after the build.

The type uses dependent sections over specified squares. The map
of total diagram types in LICS Definition 19 still needs a separate
comparison. This distinction also applies when using the result
in the flat classifier of Theorem 33.
