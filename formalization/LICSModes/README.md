# Modal judgments for LICS 2026

This Lean core package checks the ordered monoid and dependent modal
rules of §§2.2–2.3 of [The ∞-Category of ∞-Categories](https://doi.org/10.4230/LIPIcs.LICS.2026.52).
Use `import LICSModes` and `open RSTT.LICS RSTT.LICS.Mode`.
From this directory run

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/LICSModes/Examples.lean
```

See the [pilot reviews](../../experiments/LICSModes/) and
[client](../../experiments/LICSModes/Examples.lean).

## Judgments

`Mode` consists of `plain`, `flat`, `sharp` and `op`. Composition `ν ⋆ μ`
is in function order. `Mode.Cell` is the diamond with incomparable
identity and opposite. `Mode.Presentation.mul` and `.cell` prove that
the interpretation in any ordered monoid satisfying the published
relations preserves multiplication and order. `.unique` shows that
the generators determine the map. There is no twisted-arrow generator.

A context is built by `Valid.empty`, `.lock` and `.snoc`. A standalone
judgment comprises `Valid Γ` and `Derives Γ j`. The four judgments
`ty A`, `tm t A`, `teq A B` and `eq t u A` distinguish formation,
membership and typed equality. `Expr n` uses de Bruijn indices, with the
newest variable at zero. To extend by a variable annotated μ, form the
type in `Γ.lock μ`. In `(Γ.snoc μ A).lock ν`, the new variable is
available precisely when `Cell μ ν`, even after conversion. See
`Ctx.division`, `available` and `ordinary_blocked`.

The ordinary fragment contains unit, booleans with dependent elimination,
dependent sums, products and identity types. `Derives.ind` binds y and
p in a motive over the actual telescope Γ, y : A, p : Id(x,y). It needs
no postulated inverse to a separate based context. Products admit modal
domains, β and strong η. In `letMod ν μ B u v`, the motive B extends Γ
by a ν-variable of type ⟨μ|A⟩, while the branch v extends Γ by a
ν ⋆ μ-variable of type A. The scrutinee u lives under ν.
`Derives.letBeta` computes this elimination on introduction.

The last five rules of [Rules.lean](LICSModes/Rules.lean) present the
path comparison of Axiom 3 for each μ, with the forward computation at
reflexivity, inverse map and both inverse homotopies. These rules are
part of the calculus. Their interpretation is checked in the model below.

## Structural and derived results

* `Derives.ren`, `.sub`, `.weaken`, `.key` and `.regular` prove simultaneous
  structural admissibility and regularity. A regular equality certifies
  both endpoints. The substitution rules also cover the two binders of J.
* `SubOK` checks components at all accessible lock suffixes. `Morph` gives
  generated context maps, with `Morph.ok` proving admissibility and
  `Morph.keyHorizontal` checking whiskering. `key_natural`,
  `key_vertical` and `key_horizontal` are tuple equations.
* `Dense.modal` derives extension of every section with judgmental β
  from the modal eliminator. This property composes and gives uniqueness
  up to paths when restrictions agree judgmentally. `box_comp` and
  `box_identity` derive the two comparison equivalences of Proposition 8.
  `EquivOver` supplies two open terms, one for each direction, and
  two path terms in their respective telescopes.
* `along_typed` and `along_beta` implement maps along inequalities.
  `boxedApp_typed` and `boxedApp_beta` derive modal application and its
  computation. `extract_typed` and `extract_beta` give the flat counit.

## Model and scope

`Finite.eval` is independent of typing derivations. It evaluates in
finite dependent families, with complete function graphs in domain
order, singleton or empty identity types, and tagged copies for the
modalities. `Finite.eval_sub` identifies substitution with acting on
environments. `Finite.morphism` proves preservation of valid environments
by generated maps. `Finite.sound` checks every rule, and
`Finite.sound_eq` and `Finite.sound_teq` include regularity.
`Finite.noFalsePath` excludes a closed proof identifying the booleans.

All modes act by copies of a finite set in this interpretation. Its
soundness does not give the cubical model of Theorem 11. The package
does not treat universe codes, the interval, localizations, the tiny
right adjoint, or general pullback preservation from Proposition 8.
It is independent of the explicit-substitution id/flat package
[ModalSTT](../ModalSTT/).
