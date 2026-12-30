# Fin_* in the ordinary nerve and the classifying diagram

[Bridge.lean](../../formalization/RezkExamples/FinTransfer/Bridge.lean) compares the ordinary nerve from
`FamilyTransfer.FinStar.Transport` with the classifying diagram in
[ModalFin.Examples](../../formalization/RezkExamples/ModalFin/Examples.lean). The declarations
live in `RSTT.Simplicial.Transfer.FinStar.Bridge`. The ordinary category,
underlying family and §8 lifting calculations come from `FamilyTransfer`.

## What the comparison preserves

The skeleton sends n to the pointed set `Fin (n + 1)` with basepoint zero.
`fullFaithful` identifies each typed hom with all pointed functions between
the corresponding objects. The comparison preserves identities and
composition. `essentiallySurjective` moves the basepoint to position zero
in a finite enumeration, giving an isomorphism to every finite pointed
set in `Type 0`.

`inclusion` gives a natural map of bisimplicial sets. At bidegree (n, m)
it repeats an ordinary string of n arrows in each vertical coordinate.
`horizontal_transport` identifies the action of each horizontal arrow on
points with the lift computation from §8.

Two tests compare the actions on every element of ⟨2⟩.

- `fold_transport` computes the horizontal fold in the selected diagram
  by ordinary transport. Both non-basepoints map to 1.
- `loop_transport` computes the action of the vertical loop by ordinary
  transport along the transposition. It exchanges 1 and 2.

Although the transposition exists as an ordinary arrow, the ordinary
nerve is vertically constant. `vertical_missing` proves that the loop
lies outside the image in bidegree (0, 1). This tests levelwise
surjectivity. It leaves weak equivalence after completion and the Reedy
fibrancy or completeness of the classifying diagram open.

## Reproduction

With the pinned toolchain and the local path dependencies recorded in
[lakefile.toml](lakefile.toml), run from this directory

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) audits the declarations defined by this package,
including private and generated ones. Only `propext` and `Quot.sound` are
allowed. Four dependency checks walk types and proof bodies to verify use
of the imported lifting computations and the ModalFin examples. The
verified run covered 35 declarations.

The canonical Lean sources for FinTransfer now live in [formalization/RezkExamples](../../formalization/RezkExamples/). This experiment builds those same modules and retains its own checks.
