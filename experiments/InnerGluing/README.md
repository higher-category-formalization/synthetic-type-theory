# Innerness of directed gluing

The short proof in LICS omits the details of Lemma 27.
Lemma 3.11 of the longer preprint by Gratzer, Weinberger and Buchholtz
uses flat spines and a duality axiom. Here the test is the original
dependent inner horn in the open syntax. We first isolate the
interval estimate needed for that approach.

## Review 1. Gluing at a point

Let P and H be propositions and let W map to P ∨ H. In a W-local
type D, two maps P → D and H → D can be glued if they agree on
P × H. [GluingCone](../../formalization/FlatParameters/FlatParameters/GluingCone.lean)
uses the coherent cone on the join. The actual overlap path is
essential. In the constant case, glue paths from each of the two
legs using the triangle in the cone. Locality for W then transfers
the selected value and its equations from a W-indexed map back to D.
[GluingChoiceLaws](../../formalization/FlatParameters/FlatParameters/GluingChoiceLaws.lean)
gives the resulting elimination rule, with the right restriction law
and the normalization for a constant right leg.

## Review 2. Cutting a dependent restriction

For H,Q predicates on T, put P = ∏ t. Q(t). Suppose D is a family
over T and restriction of sections to Σ t. H(t) is an equivalence.
Given a family W over T, assume

* D(t) is W(t)-local, and
* Q(t) → W(t) → P ∨ H(t).

[GluingCutClosure](../../formalization/FlatParameters/FlatParameters/GluingCutClosure.lean)
gives the same restriction equivalence for t ↦ (Q(t) → D(t)).
For each proof of P first extend the prescribed section into D. At
a point of Q use review 1 to glue that extension with the original
face data. The restriction path of the extension and proof irrelevance
of Q give agreement. The right leg supplies the boundary identity.
For an input already extending over T, contractibility of the D
restriction fiber lets us replace all selected extensions by the
original one with reflexive restriction. The overlap now computes by
ap on reflexivity. The normalization of review 1 yields the other
identity. Both identities apply to the specified restriction map.

## Review 3. The original triangle test

For a square k : I → I → I, write e = k(1,1). At (x,y) with y ≤ x,
put Q = (k(x,y) = 0). The two inequalities

    e ∧ y ≤ k(x,y) ≤ e

give the required cover. If e ≤ y then Q gives e = 0, so Q holds
everywhere. If y ≤ e then Q gives y = 0 on the bottom face. We take
W to be the comparability disjunction of e and y. Simpliciality of the
fiber supplies locality without a choice of comparison.

[GluingOrdinate](../../formalization/FlatParameters/FlatParameters/GluingOrdinate.lean)
derives both bounds by testing s ↦ k(x ∨ s, s). The single interval
hypothesis left in [GluingInnerCut](../../formalization/FlatParameters/FlatParameters/GluingInnerCut.lean)
is

    ∏ (f : I → I) (j : I). (f(1) ∧ j ≤ f(j)) × (f(j) ≤ f(1)).

This holds for lattice polynomials. We keep its scope over arbitrary
functions explicit. The bounded distributive lattice rules alone give
no specified polynomial expression for an arbitrary function.
`GluingHorn.cutSquareTyped` uses this hypothesis, pointwise simpliciality
and the inner test on D to deduce the inner test for
t ↦ (k(t₁,t₂) = 0 → D(t)). The last conversions use the actual
`TT.simplex`, `TT.horn` and `Triangle.innerOn`.

The further steps for the projection use a dependent sum over the
underlying category and the displayed fibers. The coherent local lift
test is a separate obligation. This experiment has no semantic or
external straightening dependency.

## Review 4. Reconstructing the total section

The sum rule used for local limits has now been generalized in
[LimitSeed](../../formalization/FlatParameters/FlatParameters/LimitSeed.lean)
through [LimitTotal](../../formalization/FlatParameters/FlatParameters/LimitTotal.lean).
For j : A → B, fix a j-local T and let P : B → T → U. Assume that for each
f : B → T the restriction of sections of i ↦ P(i,f(i)) along j is an
equivalence. The conclusion is restriction equivalence for i ↦ Σ y:T. P(i,y).
The proof first fixes a base section, lifts the chosen fiber section and
computes on restrictions. It then transports along the equality stored
in a base restriction fiber. The contraction of this fiber compares the
selected base extension to the original one. Repacking dependent pairs
and function extensionality supply the two inverse laws.

[SumExamples](SumExamples.lean) unfolds both restrictions in the original
language. The former `Limits.totalTyped` is the specialization to a family
constant in the index. This keeps a single derivation and the original
local-limit comparison.

## Review 5. Changing the fibers

Pointwise equivalences D(i) ≃ E(i) commute with restriction on sections.
[GluingReindex](../../formalization/FlatParameters/FlatParameters/GluingReindex.lean)
only uses the inverse section maps and the counit on each E(i).
Their action on the two section spaces gives a retract of maps.
[GluingRetract](../../formalization/FlatParameters/FlatParameters/GluingRetract.lean)
constructs the inverse and the two homotopies in this situation. This
avoids equality of type-valued families in a higher universe.

Apply the display projection equivalence from
`Display.pointComparisonTyped` and postcompose functions out of Q(i).
Restriction for i ↦ Q(i) → D(i,f(i)) now gives restriction for
i ↦ Q(i) → fiber(pr₁, f(i)), where pr₁ has domain Σ y:C. D(i,y).
Review 4 therefore gives the test on the actual gluing family.
[GluingByHorn](../../formalization/FlatParameters/FlatParameters/GluingByHorn.lean)
checks the conversion along `TT.incl` explicitly.

## Review 6. A square of diagrams

Given a square u in (C → Cat) × I and any f : Δ² → C, evaluating
the first component of u at f gives a triangle of codes. Its decoder
is simplicial at each point and inner by the universal decoder tests.
Apply review 3 to the second component of u and then review 5, using
Segality of C from the decoder on a constant triangle.
[GluingDecode](../../formalization/FlatParameters/FlatParameters/GluingDecode.lean)
allows the code type to live one level above C. The subsequent substitution
uses the actual `TT.cat` and `TT.objects`. The final conversion in
[GluingInner](../../formalization/FlatParameters/FlatParameters/GluingInner.lean)
identifies the displayed family with `Directed.familyOn` and takes the
result to `Categories.inner` in the original open context.

[InnerExamples](InnerExamples.lean) checks both the original square test
and its promotion to an arbitrary triangle. The explicit interval
hypothesis of review 3 is still present. The application to the slice
uses `Directed.fromCoherentTyped` and `Directed.readsFromCoherent`.
It still takes the coherent line test and `SubtypeTest.comparison`.
No coherence witness or classification of the glued family is assumed
in the derivation of innerness.
