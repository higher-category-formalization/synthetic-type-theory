# Interpreting the two retracts of RS 5.21

For either inner horn and an arbitrary diagram on it, the interpreted
programs `Split.sectionMap` and `Split.pull` preserve the prescribed
boundary. Applying the second to the first returns the original
section. This holds over any bisimplicial parameter object, including
one in which the boundary itself varies.

This pilot addresses semantic soundness and the comparison stage of
[the research goals](../../research-goals.md). It uses the raw terms of
[Foundation](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Split/)
and the split displays and powers of
[SimplicialModels](../SimplicialModels/README.md). The reference is
[Riehl–Shulman v5, 5.21](https://arxiv.org/pdf/1705.07442v5).
Import `SimplicialSound` and open `RSTT.Simplicial.Families.Sound`.

## What is interpreted

- [Active](SimplicialSound/Active.lean) evaluates nested
  `Split.Tree` tests on every finite chain. `Active.locate` extends the
  actual face context with the true guards of a path down the tree.
  Two active leaves can be reached in a common extension. `Chart.equal`
  uses their syntactic equality there. This proves that even a
  restriction creating a tie preserves the value selected by the evaluator.
  `Chart.typedTerm` gives the system C pasting derivation using the local
  point comparisons.
- [Change](SimplicialSound/Change.lean) proves the substitution equations
  for the raw pasted term, for the selected value and for its action on
  diagrams. `action_leaf` computes the action at any provably reachable
  leaf. `Chart.natural` assumes charts for both the original and
  substituted trees.
- [Program](SimplicialSound/Program.lean) indexes a certificate by the
  literal ordinary lambda term. Its body opens an extension variable,
  evaluates it on a tree and abstracts over the new shape. The full
  shape and the prescribed boundary carry certificates for the same
  tree. `Program.independent` recovers the tree from the raw term, so
  certificate choices give the same action. `Program.boundary` checks
  restriction, and `Program.eval` and `Program.eta` give the shape rules.
- [Retract](SimplicialSound/Retract.lean) specializes to the two actual
  programs. `forwardChecked` and `reverseChecked` share their raw indices
  with the corresponding Foundation derivations. `Sound.equation` pairs
  the internal equation with the computation on sections.
  `up_beta`, `up_boundary` and `down_beta` evaluate at generalized points.
- [Fiber](SimplicialSound/Fiber.lean) represents an ordinary extension
  variable by the pullback of restriction along the given boundary.
  `Program.abstract` evaluates at the generic variable. `Program.beta`
  substitutes a section and `Fiber.Arrow.eta` recovers a morphism over
  the parameters from its action on the generic variable. The equality
  `slice_equation` holds directly between maps of these context objects.
  `Program.changeBase`, `subst_beta` and `rebase_beta` express stability
  under parameter change. The latter two use the literal substituted
  program and a supplied map between parameter objects.

## Geometric comparison

[Coordinates](SimplicialSound/Coordinates.lean) constructs `cut`,
`diagonal` and their boundary maps from the syntax certificates.
`cut_square` and `diagonal_square` are commutative squares.
`cut_diagonal` evaluates at the syntactically reachable fixed leaf.
[Formula](SimplicialSound/Formula.lean) computes the results separately
in all bidegrees, with maxima and minima expressed by comparisons of
natural numbers. The formulas use input coordinates `((x,y,z),(s,t))`.

| Missing face | Output of `cut` | Pair adjoined by `diagonal` |
| --- | --- | --- |
| 1 | `(max x s, min y t, min z t)` | `(x,y)` |
| 2 | `(max x s, max y s, min z t)` | `(y,z)` |

The public comparison lemmas are `cut_spec`, `diagonal_spec`,
`up_map`, `down_map` and `hat_map`. The last three identify the action
on powers as precomposition. The [joint comparison](../Comparison521/README.md) uses these lemmas
to identify both actions with the independent [ordinal construction](../Geometric/README.md).

## Type parameters and limits

[Dependent](SimplicialSound/Dependent.lean) accepts a display
`r : X → Y`, a name on the product of parameters and tetrahedron, and
a section on its horn. `Program.dependent` pulls back both constraints
of the extension along the interpreted square. `dependent_pointOn`
uses monicity after restriction, keeping the ordinary parameters and
the varying family. `Dependent.retract` checks the return equations for
both the family and its boundary. This is an extra semantic result.
The 5.21 syntax uses a constant carrier over the shapes.

[Post](SimplicialSound/Post.lean) tests the postcomposition used in §6
with two independent carriers, even at different Lean universe levels.
The ordinary function can vary over the parameters. `Post.typed` checks
the raw shape abstraction with its pointwise transformed boundary.
`Post.fill` acts on strict lifts, `Post.endpoint` evaluates on any
boundary point and `Post.fixed` recovers postcomposition by a global
map. `Post.up_map` and `Post.down_map` check compatibility with 5.21.

The interpretation is relative to supplied meanings of the carrier,
ordinary parameters and boundary diagram. It covers the certified
programs above. A general interpretation of arbitrary system C
derivations and substitutions, an internal universe, fibrancy, J,
relative function extensionality and the Reedy comparison remain open.
The strict retract itself requires no Segal or extensionality hypothesis.

## Verification

Run these commands here with the pinned Lean toolchain.

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) instantiates the main equalities and checks
all declarations under `RSTT.Simplicial.Families.Sound`. Its axiom audit
allows only `propext` and `Quot.sound`.
