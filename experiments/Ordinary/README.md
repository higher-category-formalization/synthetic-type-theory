# Ordinary judgments and substitution

This small calculus tests the ordinary layer design against [RS v5, §2.1 and Figure 3](https://arxiv.org/pdf/1705.07442v5#page=9). The package imports the existing Foundation interval and tope modules by a relative Lake dependency. It has its own build so the six earlier samples can still run independently.

From `experiments/Ordinary/` with Lean 4.36.0, run

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) checks substitution under a third variable, reverse transport, and the general application and projection results. In `instantiatedSection`, (2.2) produces an equality at a nested Π/Σ type. After applying the functions and substituting via (*), regularity recovers the right endpoint typing. The 61 axiom reports list only `propext` and `Quot.sound`.

## Reading the proof

| File | Main step |
| --- | --- |
| [Syntax](Pilot/Syntax.lean) and [Suffix](Pilot/Suffix.lean) | Scoped syntax, mixed laws, and the graph `Over` of a substitution lifted through a dependent suffix. |
| [Rules](Pilot/Rules.lean) | All primitive judgments and rules. Inspect `D.point`, `D.star` and the overlap premise of `D.glue` here. |
| [Base](Pilot/Base.lean) and [Prefix](Pilot/Prefix.lean) | Change points and tope assumptions, then insert independent declarations at the oldest end. |
| [Simultaneous](Pilot/Simultaneous.lean) | `Fits.eqOver` substitutes into term equality by recursion on the source prefix. |
| [Substitution](Pilot/Substitution.lean) | Run `D.act` for strict renaming first, then arbitrary typed assignments. Both use `D.replaceEq` on overlaps. |
| [Conversion](Pilot/Conversion.lean) | Compare Π and Σ codomains in the left extended context. Derive the assignment across specialized contexts. |
| [Inversion](Pilot/Inversion.lean) and [Regularity](Pilot/Regularity.lean) | Invert type formation and instantiate the fiber of a function or pair. Recover both endpoint typings for β, η, (2.2) and (*). |
| [Figure](Pilot/Figure.lean) | Derive the two displayed computations. Use cut to return to an entailed branch. Derive local equality using explicit congruence. |
| [Related](Pilot/Related.lean) and [Families](Pilot/Families.lean) | Lift two pointwise equal ordinary assignments and preserve the comparison of nested families through conversion. |
| [Congruence](Pilot/Congruence.lean) and [Dependent](Pilot/Dependent.lean) | Prove `D.typeCongr`, `D.termCongr` and `D.fiberEq`. Discharge the fiber premises of application, pairing, second projection and its β rule. |

## Binder results

- [Binders](Pilot/Binders.lean) compares `Π x : F(u), Σ y : G(u,x), H(u,x,y)` at distinct but provably equal points. `rightInner` recovers the inner family over both right declarations. `resultFormation` and `secondFormation` apply a converted variable and project its result.
- [BinderChecks](Pilot/BinderChecks.lean) checks the second β rule at a genuinely changed fiber, congruence of applications at different arguments, and substitution into an open lambda. In `noCapture`, the image of the old variable has index 1 under the lambda while the bound variable retains index 0.

For downstream proofs use `D.sndBetaOf`, `D.appCongr`, `D.pairCongr` and `D.sndCongr`. Their types omit the explicit fiber comparison used internally by the primitive rules.

## Examples

- [Example](Pilot/Example.lean) derives equality of distinct points by antisymmetry. Three dependent declarations use unit, identity types and a cover. The theorem `different` rules out accidental raw equality of contexts, terms and result types.
- [Regression](Pilot/Regression.lean) checks the first single substitution under two declarations, the entire assignment, repeated substitution and a gluing with different branches. The expected types and terms are written out. `changed` checks that the first substitution really altered the context and type.
- [Faces](Pilot/Faces.lean) specializes the glued term at each endpoint, proves the impossible branch at one and uses branch computation in a conversion.

The telescope length and nesting of ordinary binders are unrestricted. The calculus has Σ projections, with no separate dependent pair recursor. It omits J, universes and extension binders. The examples use a repeated branch to encode point occurrences, so they give no nonexistence result for lifting substitutions. See the separate [obstruction example](../RSTT/Obstruction.lean) for the scope of that result.
