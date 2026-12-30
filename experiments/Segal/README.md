# Relative extensionality and Segal types

The initial pilot tested RS 4.11–4.12,
5.1–5.5 and 5.7–5.8 against Foundation's
ordinary rules. Subsequent tests covered 5.6 and 5.9 through the end of §6.
Those modules were built here before integration. The pilot imports the
public entry points for those results.

- For 5.6 we tested the two exchanges with a strict filler, then
  separated the ordinary and shape extensionality premises. The
  [parameter semantics](../OpenModels/README.md) motivated a further
  test with those premises bound in the object language.
- For 5.10 and 5.12 we tested transport of a given triangle. Its
  inverse supplies paths for the two inner faces of 5.9.
- For 5.9 we constructed the prism family one parameter at a time.
  Restriction to the middle shuffle retains all four faces of the
  tetrahedron. The argument works independently of 5.6.
- For 5.13–5.15 we checked both whiskering operations and the
  middle-four equation. With concatenation computing on the right,
  two applications of J suffice for the latter.
- For 5.16, the four faces of the original tetrahedron were checked
  against one strict boundary term. Moving the four faces by paths
  gave the initial value for induction. We tested the general theorem
  with a free long edge and three input paths.
- For 5.19–5.20 the tests included both orders of the union, an
  arbitrary outer inclusion and the exact 4.6 instance inside a Π.

[SegalPilot.lean](SegalPilot.lean) fixes an arbitrary horn diagram k.
The examples use a local provider of the two consequences of 4.6 to
recover relative extensionality, specialize truncation preservation to
sets (index 2), and compare extensions of k to the homotopy fiber over k.
The remaining examples check both versions of 5.6 with a local provider
and with the relevant premise internalized. The [Foundation tests](../../formalization/Foundation/Tests/Segal.lean)
also use an open carrier, free evidence in both directions of 5.5 and
variable directed arrows. They check the type of the tetrahedron,
one of its inner faces, associativity and interchange on four free paths.

## Both tetrahedral horns in the pilot

[RS 5.21, pp. 29–31](https://arxiv.org/pdf/1705.07442v5#page=29)
uses the product of the horn inclusion with Λ²₁ ⊆ Δ². Write X for
the union (Λ³ₖ × Δ²) ∪ (Δ³ × Λ²₁). A diagram h on Λ³ₖ induces
a prescribed boundary on X. An extension of h to Δ³ induces a section
on the whole product by the same six leaves. Evaluation on a copy
of Δ³ inside the product takes that section back to the extension.

For x ≥ y ≥ z and s ≥ t the columns give a mnemonic for the leaves.
Maxima and minima are absent from the point syntax.

| Missing face k | Retained inner equality | Three output coordinates | (s,t) on the copy |
| --- | --- | --- | --- |
| 1 | z ≡ y | max(x,s), min(y,t), min(z,t) | (x,y) |
| 2 | y ≡ x | max(x,s), max(y,s), min(z,t) | (y,z) |

The printed six cases on p. 30 have the first formula. The proof
calls this Λ³₂. The retained equality determines that it omits face 1
in the numbering of 5.9 and 5.16. The second formula implements the
other case explicitly, without assuming an order reversal operation.

1. [Cover](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Split/Cover.lean) proves a reusable Figure 3 pasting
   lemma by structural recursion. Each binary test compares two
   points in both directions. `localize` reduces equality to the
   leaves. `pasting` constructs a typed term with a computation rule
   for **every** reachable leaf, stable under replacement of face
   hypotheses. This includes ties between distinct subtrees.
2. [Six](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Split/Six.lean) builds both trees of six leaves and
   proves membership in Δ³ and agreement on every overlap by
   antisymmetry. [Horn](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Split/Horn.lean) takes the actual
   pushout product and derives membership in the correct recursive
   horn. The first and last coordinates handle the four endpoint
   cases. Monotonicity in the two retained coordinates handles the
   fifth case.
3. [Section](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Split/Section.lean) invokes `evalPointEq` with
   these local memberships. In particular the boundary diagram only
   needs to be typed on the horn. The first leaf is always available
   on the chosen copy of Δ³ by product βη.
4. [Retract](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Split/Retract.lean) checks agreement with the
   prescribed boundary at each leaf. It verifies typing of both maps
   and the judgmental equation on an arbitrary extension. The proof
   includes computation on X and uses extension η.
5. [Inner](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Split/Inner.lean) packages the maps as an internal
   `JudgmentalRetract`. Its `omit1` and `omit2` derive 5.21 for arbitrary
   open boundary terms using `InnerAnodyne.pushoutRight` with the
   **2-horn** as the inner anodyne input. The 3-horn enters only as
   an inclusion with a provider of the outer 4.6 instances. There is
   no circular use of 5.21. The retract itself needs no 4.6.

The [open tests](../../formalization/Foundation/Tests/Tetrahedral.lean) use the promoted results.
A general inner horn theorem in the internal theory remains open. The [weighted test](../Weighted/README.md)
is an external calculation on bisimplicial sets.

## Boundary classification

The 5.22 pilot tested restriction to face 2 and reabstraction, both
judgmental round trips, composition of equivalences and the classification
of a fiber with a change of base. See [the public test](../../formalization/Foundation/Tests/Tetrahedral.lean).

## Functors and transformations

The §6 pilot checked the two instances of (6.4) against literal
component boundaries and applied the maps to open arguments. For
6.6 it first constructed the square for application. Factoring out
the two-input operation gave the same proof for composition of
functions, hence the full Gray interchanger. The [open tests](../../formalization/Foundation/Tests/Functors.lean)
now import `Foundation.RSTT.Functors`.

## Discrete types, covariant families and Yoneda

The three stages tested
the initial-face criterion, dependent triangle filling and the Yoneda maps
before promotion to Foundation. The last pilot replaced the use of
representable covariance in the recovery equation by the rows of the
connection square. For the dependent version the same square computes
the extension at an explicit pair by judgmental equality. See the
[downstream tests](../../formalization/Foundation/Tests/Yoneda.lean) and
[comparison of proof scripts](../YonedaComparison/README.md).

## Reproduction

Run from this directory with Lean 4.36.0.

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) reports the axioms of the main results and
checks the entire `RSTT.Simplicial.Segal.Split` namespace. The
[Foundation audit](../../formalization/Foundation/Tests/Axioms.lean)
enforces the bound of `propext` and `Quot.sound` throughout the imported
RSTT namespace.
