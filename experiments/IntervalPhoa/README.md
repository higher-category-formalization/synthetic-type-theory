# Endpoint evaluation and the local horn cut

The internal statements live in
[`GluingHorn.Phoa`](../../formalization/FlatParameters/FlatParameters/PhoaPrinciple.lean).
They use the interval constants and eliminators already present in
`FlatParameters`. No new basic symbol has been added.

* `deriveTyped` proves that the pointwise equation
  `f(i) = f(0) ∨ (f(1) ∧ i)` alone implies
  `f(1) ∧ i ≤ f(i) ≤ f(1)`. Taking the equation at one also yields
  the needed comparison of the endpoints.
* `toNormalTyped` obtains the equation from endpoint order and
  joint injectivity. It compares the given function to the explicit
  interpolating polynomial.
* `impliesUnaryTyped` and `impliesCutTyped` are derivations of closed
  implications, the latter with conclusion the original
  `GluingHorn.innerCut`.

The semantic namespace is `RSTT.Triangulated.Context.A2.Phoa`.
[`iso`](../../formalization/TriangulatedModel/TriangulatedModel/PhoaIso.lean)
identifies the actual internal interval power with the represented
two-simplex. It sends a function to its values at one and zero, in
that order. Its inverse is the polynomial above. The proof uses the
fact that a cell of the power is a monotone map on a shape extended
by a final binary coordinate. It allows arbitrary parameters, including
vertical simplicial degrees.

[`arrows`](../../formalization/TriangulatedModel/TriangulatedModel/PhoaTerms.lean)
compares this power with the split dependent product. The application
equation, substitution law and endpoint test hold on terms of this
product. The model has sections `principleTerm`, `normalTerm` and
`unaryTerm`. The last two commute with arbitrary substitutions. Their
types are read from the original raw statements by the Russell graph,
as checked by [Examples.lean](Examples.lean). This is a semantic
construction of the premise of the internal implication. No raw term
proving this premise in the LICS calculus has been assumed or derived.

## Scope of the axioms

In *Directed univalence in simplicial homotopy type theory*, Axiom 10
is duality for finitely presented interval algebras. Lemma 3.7 uses
the free algebra on just one generator. The LICS 2026 list specifies
a bounded distributive lattice (A2), global endpoints (A4), a
discreteness criterion (A5), detection by all cubes (A6), stability of
simplicial reflection on simplices (A7) and a right adjoint to interval
exponentiation on flat data (A8). A4 describes points in the empty
cubical context. The horn application needs maps depending on the
other interval coordinate. A proof just for global endomaps would
leave that parameter untreated.

## Checks

Run from the repository root. The extra search path supplies the full
FlatParameters library for the client. The model package itself keeps
its selected dependency list.

```sh
(cd formalization/FlatParameters && lake build FlatParameters.PhoaPrinciple)
cd formalization/TriangulatedModel
lake build TriangulatedModel.PhoaPrinciple
lake env bash -ec '
  export LEAN_PATH="$PWD/../FlatParameters/.lake/build/lib/lean:$LEAN_PATH"
  lean -j1 ../../experiments/IntervalPhoa/Checks.lean
  lean -j1 ../../experiments/IntervalPhoa/Examples.lean
'
```

The first pilot checked the generic lattice arguments before specializing
them to the interval constants. Its 521-job package build passed. The
second pilot compared actual powers, applications and arbitrary context
changes before interpreting the source types. The 6,626-job module
build and 6,695-job root build passed. The joint audit covered 11,600
declarations and 13 dependency tests. The client also checked both horn
implications and the three original source expressions.
