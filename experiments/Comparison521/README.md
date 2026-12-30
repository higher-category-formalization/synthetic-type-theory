# From the six branches to ordinal geometry

The [syntax experiment](../SimplicialSound/README.md) interprets the
terms of [RS 5.21](https://arxiv.org/pdf/1705.07442v5#page=29) by
evaluating active leaves of the actual syntax trees. The
[geometric experiment](../Geometric/README.md) constructs a retract
using ordinal maps, then transports it to the actual simplicial shapes.
This package imports both. It proves equalities between their results
in ordinary Lean.

## Comparison

Import `Comparison521` and open `RSTT.Simplicial.Transfer.Comparison521`.
[Comparison521.lean](Comparison521.lean) works uniformly in the
choice of missing face, including both orders of the middle coordinate.

- `cut` and `diagonal` identify the two pairs of maps in all bidegrees.
  The two coordinate specifications are proved independently. This
  includes restrictions that introduce equalities between coordinates.
- `rimCut` and `rimDiagonal` identify the maps on the two prescribed
  shapes. Each follows by cancellation of a monomorphism in the
  corresponding commutative square. `hat` identifies the two prescribed
  diagrams on the union.
- `toGeometric` and `toSound` change the boundary proof and keep the
  section map fixed. `up` and `down` identify both operations on actual
  strict extensions after that conversion. `mixed` uses the geometric
  section and the interpreted retraction. The [tests](Checks.lean)
  also check the opposite combination.
- `nerve` computes the unique tetrahedral filler of an ordinary nerve
  by using the interpreted `Split.pull` on a geometrically chosen larger
  filler. Both the nerve and the parameter object are arbitrary.
- `raw` identifies the syntax for the §6
  postcomposition maps with the independently tested two-carrier
  operation. `post` compares a parameterized action on the larger
  extension with the geometric inclusion of the postcomposed filler.
  `postDirected` recovers ordinary postcomposition on the underlying
  maps of directed diagrams when the parameter is fixed.

## Hypotheses and scope

The retract comparison requires neither a Segal hypothesis nor a chosen
inverse. Only the application to nerves uses strict uniqueness. The
ordinary `Cat` used by these experiments has independent object and
arrow universe levels. The proofs operate on concrete bisimplicial
objects and the displayed fragment of the syntax.

The internal argument of 5.22
uses contractibility in the object language. Transferring it would also
require the interpretation of identity types, J, the relevant instance
of 4.6 and the contractible-fiber criterion. The comparison here does
not supply these or a general Reedy soundness theorem.

## Verification

Run from this directory with the pinned Lean toolchain.

```sh
lake build
lake env lean Checks.lean
```

The audit covers all declarations under
`RSTT.Simplicial.Transfer.Comparison521` and allows only
`propext` and `Quot.sound`.
