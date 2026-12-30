# Which point comparison should Foundation use?

**Recommendation.** Keep the existing shape-relative rule C for work on the
later mathematics. Mark it as an explicit choice of calculus. Keep A as
the reference for claims about the displayed rule and B as a useful bound
on the assumptions of the product proof. The strongest evidence for C is
the comparison of two evaluations of an arbitrary section on an overlap
in 5.21 and 8.8. Theorem 4.2 already works in B.

This assessment uses [the pinned goals](../../research-goals.md), in
particular the separation between checking, elaboration and interpretation.
The [experiment](README.md) changes no Foundation declaration.

## Three readings of equality

In all three systems, `B` contains the cube context Ξ and tope context Φ.
Let `s,t : I` be points of Ξ. The whole-cube rule `point` is present in each
system. Its equality premise can use Φ.

| Rule available | Where the generic typing of a is given | Required equality of s and t |
| --- | --- | --- |
| A, B, C · `point` | Ξ,x:I with Φ weakened under x | Ξ ∣ Φ ⊢ s ≡ t |
| B · `pointOn` | Also assume ψ(x) | Ξ ∣ ∅ ⊢ s ≡ t, also supplied in Φ |
| C · `pointOn` | Also assume ψ(x) | Ξ ∣ Φ ⊢ s ≡ t |

Both shape rules require ψ(s) and ψ(t) in Φ. Figure 2 transports one
membership along equality, so requiring both makes evidence explicit.
The result compares a[s/x] and a[t/x] at A[s/x] in Γ[s/x]. Γ can depend
on x. B permits the fixed theory's laws in its empty-context proof.
Product βη is one source of such proofs.

1. [RS v5, pp. 9–10](https://arxiv.org/pdf/1705.07442v5#page=9)
   prints the same Φ in both premises and in the conclusion of (2.2).
   The first premise already lives in Ξ. In a scoped reading, a fresh x
   cannot occur in that Φ. An arbitrary Γ in the second premise can still
   depend on x. The accompanying explanation motivates treating point
   equality judgmentally, which suggests a broader intent than the precise
   display establishes.
2. In the [syntactic example after A.5, p. 67](https://arxiv.org/pdf/1705.07442v5#page=67),
   arrows of C₀ are tuples modulo provable equality in the cube context.
   For example, pairing both projections gives the identity there. This
   motivates B. The syntax uses raw tuples, and changing a representative
   inside an ordinary judgment requires a proof. Even categorical
   reindexing up to isomorphism would need a coherence argument to justify
   judgmental equations. Equality after restricting to Φ can hold for
   distinct C₀ arrows.
3. [A.7 and footnote 13, p. 68](https://arxiv.org/pdf/1705.07442v5#page=68)
   leave the categorical analogue of (2.2) unspecified. In the
   bisimplicial example of A.5, if s and t agree on the interpreting
   subobject of Φ and both land in ψ, the two maps into ψ agree by
   monicity. Reindexing a family and a section along this common map
   motivates C. Passing from equality of maps to the chosen interpretation
   of judgmental equality still requires a substitution and coherence law.

**The role of (*).**
Substitute the same ordinary term for a variable on both sides of an
existing equality, through the dependent suffix. After (2.2), such a
substitution in Γ[s/x] might have no generic lift to Γ. This explains
why the last-rule argument can get stuck. Primitive (*) accepts that
ordinary substitution. It supplies neither ψ(x) for a fresh point nor
a comparison of two different point substitutions.

**Related work.** [Kudasov, Sim and Ahrens, E.1–E.2, pp. 38–39](https://arxiv.org/pdf/2607.12207v1#page=38)
distinguish ordinary substitution into a boundary equation from point
substitution. Their [Appendix G, pp. 42–43](https://arxiv.org/pdf/2607.12207v1#page=42)
appeals to (2.2) for the tope equality step.
[Figure 30, p. 54](https://arxiv.org/pdf/2607.12207v1#page=54)
lets unification use equality proved in Φ. This supports testing a local
rule in a checker. A point equality check and its use under a *restricted*
application are separate translation obligations. These passages do not
supply a derivation of C in A.

## Theorem 4.2

[RS pp. 19–20](https://arxiv.org/pdf/1705.07442v5#page=20) distinguish
exchanging abstractions from currying through the middle. The
composites must be judgmentally equal to the identities.

| Lean result | Sufficient inputs and scope |
| --- | --- |
| A · [`Grid.iso`](PointComparison/Exchange.lean) | Give Y in two independent shape variables, and a single boundary expression b typed against Y on both strips φ×ζ and ψ×χ. Open twice, exchange variables **and their two hypotheses**, and close twice. The exchange squares to the literal identity substitution. Extension βη proves both inverse laws. |
| A · `Grid.ofProduct` and `ProductExtension.forward` | Starting with a family X and a boundary a over the product, pairing supplies both strips with Y = X[pair] and b = a[pair]. Either forward map from the center is available. |
| A · [`ProductExtension.fullIso` and `fullCurry`](PointComparison/Full.lean) | Full factors and empty boundary. Cut the redundant membership before each use of (2.2), then discharge the boundary by absurdity. This gives an internal isomorphism with the center for a dependent product family. |
| B and C · `ProductExtension.both` and `ofTwoVariables` | Arbitrary shapes and prescribed union boundary. Both internal isomorphisms with the center check, including the statement starting with Y in separate variables and a at Y[proj]. |

There is a real difference between the first and last rows. Given only
a : Y[proj] on the union, pairing gives a[pair] at Y[proj][pair]. To get
the *literal* Y in the first row one needs conversion, or must already
have the two strip typings at Y. Switching to a product family and then
pulling it back changes the statement if that conversion is missing.

The current general product proof uses η for z and ⟨π₁z,π₂z⟩ on the
family, the prescribed boundary and the generic section. The reverse
composite uses both projection β equations on the doubly opened term.
Even a constant family leaves that neutral section to compare. All three
point equations hold with empty tope context. B checks the original
proof with this extra requirement propagated through the comparison
induction and base change. The [generator](prepare.py) pins the sources.

## Later uses

The table assesses the indicated *step*. An A or B entry does not
assign a whole theorem with all its dependencies to that system.

| RS v5 | Step and assessment |
| --- | --- |
| [4.3–4.5, p. 21](https://arxiv.org/pdf/1705.07442v5#page=21) | Pairing, successive extensions and a union use the same generic point. The [earlier A proofs](../Section4/README.md#pilot-history) predate the addition of `pointOn`. |
| [5.5, pp. 24–25](https://arxiv.org/pdf/1705.07442v5#page=24) | Passing between the diagonal as a subshape and the interval can require h(s,t) ≡ h(s,s) for arbitrary h on the diagonal. This direct inverse calculation fits C. A prior presentation by an interval term can avoid this step for that term. |
| [5.6 and 5.8, p. 25](https://arxiv.org/pdf/1705.07442v5#page=25) | Rearranging two binders can use direct exchange. Evaluations of the arrow in the degenerate 2-simplex use the full interval. A permits local point equality there. |
| [5.9, p. 26](https://arxiv.org/pdf/1705.07442v5#page=26) | Gluing the two copies of a triangle on their common diagonal suggests C for a general triangle. A prescribed diagonal in a 2-cell can instead reduce both evaluations to the same interval arrow if its boundary computes there. The coordinate projection redexes in the middle shuffle are global. |
| [5.20, p. 29](https://arxiv.org/pdf/1705.07442v5#page=29) | The argument uses the middle comparison of 4.2, covered by B, then relative function extensionality (4.6) separately. |
| [5.21, p. 30](https://arxiv.org/pdf/1705.07442v5#page=30) | Two of the six branches evaluate g at (t₁,t₂,t₃) and (s₁,t₂,t₃). The two inequalities on the overlap give t₁ ≡ s₁. This is a C use for g on Δ³ and likewise for h on the horn. Adding lattice operations would change the cube theory. |
| [6.3 and 6.6, pp. 32–33](https://arxiv.org/pdf/1705.07442v5#page=32) | The shape case of transformation extensionality can exchange the binders directly with the strip data. A map already given on a whole square admits local comparison by A. |
| [7.3, p. 35](https://arxiv.org/pdf/1705.07442v5#page=35) | The retract uses the degenerate triangle of 5.8. Matching an arbitrary original triangle to its diagonal restriction presents the same issue as 8.8 unless boundary computation applies. |
| [8.8, pp. 38–39](https://arxiv.org/pdf/1705.07442v5#page=39) | Given ν on Δ² over the composite, the extension needs ν(t,s) ≡ ν(t,t) on s ≤ t ∧ t ≤ s. The boundary s = 0 does not cover the diagonal. The base triangle and then the section can both use C. |
| [8.21, pp. 43–44](https://arxiv.org/pdf/1705.07442v5#page=43) | Two *different lifts* need not agree judgmentally on the diagonal. C only compares instances of a common generic expression. Discreteness, paths, relative function extensionality and transport still matter here. |
| [8.31, p. 46](https://arxiv.org/pdf/1705.07442v5#page=46) | In the two pastings, the varying evaluations of a fixed lift have full interval domain. A and ordinary congruence handle that comparison. |
| [9.1, pp. 46–47](https://arxiv.org/pdf/1705.07442v5#page=47), [10.3, p. 51](https://arxiv.org/pdf/1705.07442v5#page=51), [11.3, p. 54](https://arxiv.org/pdf/1705.07442v5#page=54) | Yoneda uses earlier covariance results. Pointwise isomorphisms use transformation results. The adjunction data refer back to the horn results via 5.22. These are downstream dependencies. These passages give no independent reason to strengthen point comparison further. |

### What Lean checks

- [`Six.lands` and `Six.agreement`](PointComparison/Six.lean) factor the
  six branches into the two choices of the first coordinate and three
  choices of the last two. All six land in Δ³ given t₃ ≤ t₂ ≤ t₁.
  For any two active branches, antisymmetry and transitivity give equality
  coordinatewise. One membership proof suffices by Figure 2 transport.
  C then gives judgmental agreement. This separates the agreement check
  from the paper's horn-membership cases, which remain separate work.
- [`Overlap.diagonal` and `Overlap.dependent`](PointComparison/Overlap.lean)
  check fiber equality and evaluation equality on the overlap, then
  actually paste at arbitrary coordinates. The construction first extends
  the base triangle to c. Its two branch computations and ordinary
  `fiberEq` give the conversions into the family over c. Pasting ν yields
  a term and both branch computations, including restriction back to the
  original triangle. The bottom-edge extension data, the full retract
  on extension types and the contractibility argument are outside this test.
- [`localPair` and `noGlobalPair`](PointComparison/Separation.lean) exhibit
  the same pair (x,y), (x,x) in the overlap context. The local equality
  holds. With the hypotheses forgotten, the two-element chain admits
  x = 1 and y = 0. Hence the B constructor's global premise is impossible
  for this pair. The counterexample only separates **premises**.

## Admissibility and next steps

[`compareRedundant` and `fullEval`](PointComparison/Displayed.lean)
recover the comparison in A whenever membership holds at the fresh point.
`byBoundary` uses two boundary computations, given comparable prescribed
values and fiber conversion. A section already presented by a whole-cube
term can likewise be compared there. Assuming such a presentation while
constructing the square in 8.8 would leave the extension problem open.

The problematic case of induction is a neutral application g(u(x))
whose argument belongs to the domain only under ψ(x). Substitution gives
two well-typed applications. Figure 2 transports membership. The existing
`evalEq` varies the function at a fixed argument. Using (2.2) on the
whole expression still requires typing it at an unrestricted x. A cover
argument would need agreement of the branches on the very overlap under
study. No general derivation in A, or reduction of C to B, was found.
No non-admissibility or conservativity theorem is claimed.

An application rule is a possible smaller interface. With the ordinary
context pulled back from the base, `fromEvaluation` in A assumes comparison
for all applications of a shape function with empty boundary at the given
points, plus conversion between the two fibers. Abstract the body and use
β twice to recover shape-relative term comparison. The assumptions are
explicit parameters. The [subsequent application experiment](Evaluation.md)
resolves the varying telescope case **assuming E**, even when the added
rule only compares evaluations of ordinary variables. The
[generic diagonal](Diagonal.md) reduces the remaining question in
A to a single ordinary variable for each shape. The later examples use the fixed-context
interface, so they do not establish the minimality of unrestricted C.

1. **Foundation.** Keep the existing C constructor distinct from (2.2).
   Expose lemmas for global product comparison and local evaluation.
   Retain replay against A and B for results advertised at those levels.
   A dependency audit needs actual restricted derivations or verified
   proof replay. Lean axiom counts alone cannot distinguish constructors
   of an inductive family.
2. **Relative soundness and proof transfer.** [`sameRestriction`](PointComparison/Restriction.lean)
   proves equality of maps into a shape subtype on satisfying valuations
   in the set interpretation of points and topes. `sectionAlong` checks
   transport of a section with a dependent environment along equal maps.
   A target model must validate this action compatibly with substitution,
   also under a varying Γ. The set exercise supplies neither a Reedy model
   nor a comparison with a specific presentation of ∞-categories.
   The [earlier relative soundness pilot](../Semantics/relative.md#where-the-rules-enter)
   goes further in its supported set fragment. Its `pointOn_sound`
   handles a dependent telescope, while `Supported` excludes the
   ordinary Π rules. The present test isolates the restriction argument
   independently of that particular representation of ordinary values.
3. **Checker.** Check point typing, both memberships, and an equality
   certificate with its exact face context. For B replay that equality
   with no face assumptions. For C retain Φ and validate the generic
   judgment under ψ. Distinguish checker acceptance, correctness of the
   source translation and validation of C in the chosen model. A global
   cache of point equations must exclude equations proved only on a face.
4. **Follow-up.** Use 8.8 as a dependent test of semantic reindexing and
   5.21 as a test of overlap checking. Revisit the telescope comparison
   when extending the type grammar. Conservativity and separation for the
   ordinary layer remain research questions.
