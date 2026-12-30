# Point comparison in RSTT

> **Historical experiment.** The generator uses earlier Git trees that are absent from this snapshot. The regeneration instructions and results below document the original run.

Run in this directory from a checkout with the pinned commits in `prepare.py` available.

```sh
python prepare.py
lake build
lake env lean ChecksDiagonal.lean
lake env lean ChecksEvaluation.lean
lake env lean Checks.lean
```

For the second run, replace the first command with `python prepare.py --with-j`
and issue the same four Lake commands. This includes the annotated
curried J of `b2029b9` in all five systems. The audit reports whether
the three J rules occur in all five derivation families and all four
replay sources. Both runs use the same proof of `admissible`.

[The generic diagonal](Diagonal.md) reduces admissibility in A to a
schema with one ordinary variable. `ChecksDiagonal.lean` verifies the
separate import closure of the proof and a conditional obstruction.

The preparation step uses local Git archives and writes Lean sources to the
ignored `generated/` directory. The experiment has its own Lake build tree. All five
systems share the cube, tope and simplicial layers from `b2d7e0c`.

- **A** (`Displayed`) takes the ordinary derivations of `cb2ea56`, before
  `pointOn`. It also imports the product maps and face restrictions from
  `b2d7e0c`, checked against this older core. “Displayed” refers to the
  point comparison rule. This baseline still includes the project's
  conventions for other rules, including primitive (*).
- **B** (`Absolute`) takes `b2d7e0c` and strengthens the premise of
  `pointOn`. In addition to the ambient sequent it requires a derivation
  in the same cube context and theory with **empty tope context**.
  Membership in the shape can still use local hypotheses. The original
  whole-cube rule retains its ambient equality premise.
- **C** (`Ordinary`) takes the unmodified derivations at `b2d7e0c`,
  with both whole-cube and shape-relative comparison.
- **A + E** (`Evaluation`) and **A + Eᵥ** (`Variable`) extend A by
  application congruence with explicit fiber conversion. Eᵥ allows only
  an ordinary variable in function position. Both derive general `pointOn`.
  See [the proof, assumptions and replay checks](Evaluation.md).

The B transformation also propagates the stronger premise through base
change and the comparison lemmas. This rechecks the actual structural
proofs and both formulations of 4.2 in separate Lean namespaces.
`Checks.lean` checks the baseline, the presence of the relevant results
and the transitive axiom dependencies of all imported RSTT declarations.
`ChecksEvaluation.lean` tests the forward proofs in an environment
that excludes C and the generated source trees for proof replay.

`PointComparison/Exchange.lean` proves an internal judgmental isomorphism
between the two iterated types in A. The family is given in two independent
shape variables. A single raw boundary term must type on both strips of
the grid. `Grid.ofProduct` obtains these data by pulling a product family
and its prescribed boundary back along pairing. See `Grid.iso` for the
direct proof by exchange, including both equations between composites
and identities.

See [Results and recommendation](Results.md) for the interpretation of
the rules, a source-by-source assessment and the limits of these tests.

## Other checked examples

- `Full.lean` specializes the pinned product computation and currying
  proofs to A. It checks the middle comparison for full factors and
  empty boundary, including an instance with only context and family
  formation as inputs.
- `Restriction.lean` proves equality of restricted maps in a set
  interpretation and a dependent reindexing lemma.
- `Displayed.lean` gives two sufficient conditions for local evaluations
  in A, and a conditional converse for a proposed application rule.
- `Separation.lean` separates the premises of B and C on a square using
  the two-element chain. The model only interprets points and topes.
- `Overlap.lean` checks the dependent pasting step of 8.8 in C. It builds
  the square for the base map, then derives the conversions needed for
  the section. Both computations are included.
- `Six.lean` factors the six cases on p. 30 into two independent choices,
  proves simplex membership and checks pairwise agreement in C for any
  domain containing the first argument. This also applies to a horn when
  the relevant membership proof is supplied.
