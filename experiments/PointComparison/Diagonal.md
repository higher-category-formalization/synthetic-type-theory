# The generic diagonal in A

[Minimal](PointComparison/Minimal.lean) · [Equivalence](PointComparison/Diagonal.lean) · [Isolation and tests](ChecksDiagonal.lean)

Fix the theory of cubes and topes and a single shape D = {z : I | ψ(z)}.
All the following schemas refer to actual derivations in **A**. Each
schema ranges over arbitrary ambient bases B = Ξ | Φ, including any
parameters in Ξ. The proof works separately for each D.

| Schema | Input and output |
| --- | --- |
| `On` | General shape-relative `pointOn`. Both the ordinary context Γ(z) and the type of the compared term may depend on the point. |
| `One` (E₁) | Form F(z) on D in the empty ordinary context. Given s,t in D with s ≡ t in Φ and a derivation of F(s) ≡ F(t) in the empty ordinary context, derive f(s) ≡ f(t) at F(s) in the context with f : Π(z : D) F(z) as its sole variable. |
| `Generic` (G) | Form F(z) as in E₁, then introduce fresh x,y : I, the faces ψ(x), ψ(y), x ≡ y and just f as above. Derive f(x) ≡ f(y) at F(x), with no fiber comparison premise. |

The equality of points is a tope sequent. All type and term equations
are judgmental. The product binding z has empty boundary. The terms of
these schema types are functions returning A proof trees. No schema is
added to A as an inference rule.

## Verified transformations

1. `On.generic` opens f at a generic point of D and compares this term
   at the two fresh points. De Bruijn indices 1 and 0 denote x and y.
   The original family can depend on the entire ambient base. It is
   weakened along the map forgetting x and y.
2. `Generic.one` pulls the whole derivation back along x ↦ s and y ↦ t.
   `Diagonal.specialize` supplies the simultaneous substitution with a
   proof for every old face. `Diagonal.cancel` recovers the original
   parameters. The input comparing the two fibers is unused.
3. `One.closed` substitutes a given closed section for f by (*) with
   empty suffix. In particular the section can be λz.a(z). This is the
   only call to E₁ in the [three-stage proof](Evaluation.md#from-e-to-c).
   The ordinary telescope induction uses Π to reach the empty context.
   The formation induction compares each family, and the final induction
   compares telescopes in prefix order. When descending under a new
   shape binder, the base changes and the compared shape D stays fixed.
   Thus `One.onShape` requires E₁ only for the same D. No injectivity
   of Π is required.

`on_iff_one`, `one_iff_generic` and `on_iff_generic` state equivalence
of existence of the corresponding transformers. `all_iff_generic`
assembles the equivalence for a transformer uniform in all shapes.
`Generic.compareType` recovers actual fiber conversions under arbitrary
dependent ordinary contexts from G alone.

The generator [evaluation.py](evaluation.py) reuses the inductive proof
of [Evaluation.lean](PointComparison/Evaluation.lean) in the Displayed
namespace. It passes E₁ as an explicit field instead of the primitive
evaluation constructor. The output is `generated/Replay/Reduction.lean`.
The isolated check rejects imports of B, C, A + E and A + Eᵥ as well as
the corresponding extra constructors in A.

## What remains open

This reduction leaves the existence of any of these three transformers
open. [ChecksDiagonal.lean](ChecksDiagonal.lean) specializes E₁ to the
following single proposed obstruction Z in the simplicial theory.

```
D₀ = {z : 𝟚 | z ≡ 0₂}
x : 𝟚 | x ≡ 0₂ | f : D₀ → unit ⊢ f(x) ≡ f(0₂) : unit
```

`ZeroTest.obstruction` assumes failure of derivability of Z and deduces
failure of the general rule already for D₀. No such failure is proved.
A derivation of Z would only settle that example. A prospective
countermodel must validate the complete source calculus in question.

## Checks

The [reproduction commands](README.md) support the pinned A fragment
and its version with annotated J. Both ran the isolated diagonal check.
The audited results use at most `propext` and `Quot.sound`. The
PointComparison package does not include any universe rule or a witness
for 4.6.
