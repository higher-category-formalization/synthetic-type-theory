# Open diagrams, typed functions and identity elimination

The subsequent [graph interpretation](graph.md) handles all rules, including ordinary λ and the internal retraction in 3.6, in a separate class of discrete models. The limitations below refer to the value-tree experiments.

The proofs target [the Foundation rules](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derivation.lean) with the annotated curried J and primitive shape-relative point comparison. They address the semantic part of [the research goals](../../research-goals.md). They have three different scopes.

| Scope | Checked result | Limit |
| --- | --- | --- |
| Actual RSTT proof trees | `Relative.sound` on the original fragment, `Relative.soundJ` on a larger fragment with J and application | The second interpretation stores **constant** ordinary functions. Both checks exclude ordinary λ. |
| Typed operations in sets | Arbitrary dependent functions, discrete identity, relative extensionality, a bridge to the tree fibers | No recursion on arbitrary Foundation proof trees with ordinary functions |
| One-object groupoid | Two distinct transports allowed by the same erased data | A local coherence test. No interpretation of all of RSTT in groupoids |

## Open terms of Proposition 3.6

[Triangle](Semantics/Triangle.lean) uses the original `Supported` check and the actual [triangular retraction](../../formalization/Foundation/Foundation/RSTT/Simplicial/TriangleRetract.lean). Fix a model of the simplicial tope laws, a valid assignment and a supported input derivation for a triangular diagram f with values in A.

- `branches_valid` validates the **conclusions** of the original paste and overlap derivations. On the overlap, both inequalities hold in the same assignment, so `diagEq` identifies the points by antisymmetry. Outside the overlap the value at the original point is needed only on its own triangle.
- `extend_valid` checks every semantic point of the square, including points with no name in the syntax. `restrictExtend_valid` uses the second guard on the triangle and section η.
- `Functions.equation` turns the bodies into actual maps between interpreted fibers and proves their retraction equation by function extensionality. It assumes a supported typing for the bound triangular diagram variable. These maps are external functions.
- `Certificate.checked` constructs independent supported derivations of the paste, extension and retraction judgments for a free ground-valued diagram variable. The ground set may be nontrivial. The overlap derivation uses `Derivation.pointOn` itself.

The first three results do not require proving that the exact proof trees assembled by all the generic structural lemmas preserve `Supported`. In particular, the internal pair of ordinary lambdas in `TriangleRetract.retract` is outside both fragment checks.

## Point comparison through a shape

[PointOn](Semantics/PointOn.lean) separates three obligations.

1. **Factor on the face.** B denotes only valuations satisfying the current assumptions. The two points land in the subtype D of the ambient cube I. The inclusion D → I is monic, so equality there gives `factor_eq` in D. Pairing with the identity of B gives `pair_eq`. The resulting map into the space of valuations over D equals the one computed by the syntactic membership substitution (`pull_member`).
2. **Reindex dependent data.** In a split category with families, `Tel.specialize_eq` compares the whole dependent telescope, the map back to its original total space, a type and a typed term. Equality of the restricted arrows suffices. `telescope_eq` applies this to the valuation spaces in sets.
3. **Compare with syntax.** In the tree interpretation `observe_ps` commutes actual simultaneous point substitution with the pullback on valuations. `comparison` combines this with equality of the restricted arrows. The compared observations contain the context predicate, the final type predicate and the value. `Relative.pointOn_sound` additionally proves typing on the selected side.

These are Lean equalities. Definitional equality of all reindexed objects is unnecessary. Interpreting any given syntactic context as a telescope in an arbitrary target CwF still needs a construction and a substitution theorem in that target.

## The two interpretations of ordinary functions

**Raw trees.** [Relative](Semantics/Relative.lean) uses a common strictly positive value tree. An arbitrary field `Value → Value` in a constructor would violate strict positivity. The new constructor stores a single output v, and application returns v. A constant belongs to a dependent product precisely when v lies in the codomain at *every* valid input. Under `WithJ` the check permits Π formation and application, their congruences, and all three J rules. It rejects `lam`, `lamEq`, `piBeta`, and `piEta` anywhere in the tree. This is a model of a restricted set of rules. It cannot account for a general identity function on a two-element ground set.

This restriction still suffices for arbitrary **dependent** J motives in the fragment. A path value forces the endpoint to equal the base point and the path to equal the reflexivity value. `j_member` uses simultaneous substitution to identify C(y,p) with C(a,refl). Hence the eliminator can return d after two constant applications. `soundJ` checks the actual rules `idElim`, `jBeta` and `jEq` along with conversion, (*) and the comparison rules. [BasedTest](Semantics/BasedTest.lean) checks a free variable a and the motive C(y,p) = Id(p,p) in the carrier Id(a,y), which uses both binders. Its β derivation fails the old fragment check and passes the new one.

**Typed sets.** [Typed](Semantics/Typed.lean) takes dependent functions in Lean as ordinary semantic products. `pack` and `unpack` identify dependent sections with the corresponding typed terms of `sets`. Abstraction, application, β, η and reindexing hold for arbitrary functions. Based J uses equality lifted into the carrier universe. The file checks computation, uniqueness from computation in this discrete setting, conversion under motive equality, lifting through the two new entries, and commutation with substitution. This use of discrete identity validates extra equations. It provides no syntactic principle identifying all paths in RSTT.

[Fibers](Semantics/Fibers.lean) and [Functions](Semantics/Functions.lean) compare the two calculations. A tree fiber is the subtype of values in the interpretation of a given type. Its typed elements are independent of the supported proof tree. `close` interprets the ordinary abstraction of a supported body as an external function, with β given by raw substitution. `Based.read_eliminate` compares the interpretation of the annotated `Tm.j` with the typed curried operation. The comparison of the two domains and the motive in `same_of_derivations` requires agreement only at typed inputs. `J_ps` and `J_sub` transport the whole function along equality of the reindexed signature, using the actual syntax operations under both binders.

No operation in these files embeds the entire external function space back into the value tree. In particular, discharging the semantic obligation of an ordinary Π rule with full λ still requires a different argument on syntax.

## What the annotation preserves

The [local test in permutations](Semantics/Motives.lean) distinguishes two motives even though discrete semantics cannot. Consider a one-object groupoid of permutations. A based path p is a permutation. The unique arrow from p to q changes the endpoint by q ∘ p⁻¹. The family Id(a,a) transports loops by the identity. The family Id(y,y) acts by conjugating with the change of endpoint. Both have the same set of loops at every object.

Naturality and computation force J to take d to its transport along the arrow from reflexivity. With d swapping the first two letters and q swapping the last two, `disagree` proves that the values differ. `no_erased_elim` rules out a single operation of the erased inputs satisfying both transport laws and computation.

This matters after specializing y to a. The same d and q then give identical input and output types for the two choices of motive. A surface language can omit the motive if elaboration still records the chosen family. The annotated `Tm.j` records it in the result telescope. The local example establishes neither an inconsistency of an erased calculus nor coherence of all the remaining implicit annotations. It identifies an obligation for any proposal to interpret erased syntax independently of derivations.

## Relative function extensionality

For [RS v5 §4.4](https://arxiv.org/pdf/1705.07442v5#page=22), fix a shape map j and a family with given centers and contractions in sets. The centers satisfy the prescribed boundary by equality. Subtype extensionality and Lean function extensionality contract the space of sections. `Typed.relativeAt` packages the result over a context and `relative_sub` verifies stability. This calculation works for arbitrary j in sets. The RSTT judgments still use the indicated shape inclusions.

- `Boundary.sectionIso` identifies a typed space of sections with the fiber of the actual extension syntax. `Boundary.ofFormation` obtains a contraction of this fiber from a supported formation derivation and semantic contractions of its fibers. This is a semantic witness in sets. It supplies no new object-language derivation.
- [RelativeFunext](Semantics/RelativeFunext.lean) checks the [Foundation type of the 4.6 assumption](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derived/Identity/Relative.lean). `Contraction.read` and `write` relate its internal contraction type to typed contractions. A section of contractions gives a contraction of the extension. The arrow in 4.6 can have constant output since its codomain is independent of the input section. `instance46` chooses an output from the codomain predicate alone, with a default if that predicate is empty. This case can arise only when the input type is empty. `witness_sub` and `witness_ps` prove strict compatibility with simultaneous substitutions. This construction uses classical choice in Lean.
- [Happly](Semantics/Happly.lean) proves membership for the value of the [actual term (4.7)](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derived/Identity/Homotopy.lean). Its external map is evaluation of that value. `Happly.iso` proves this map invertible on the interpreted fibers. Section η and discreteness suffice to recover equality from a typed homotopy. The isomorphism in Lean does not interpret an arbitrary proof of the internal equivalence type.
- `Typed.relativeIso` uses the map (4.7) by J. In this interpretation pointwise equality implies equality of constrained sections and the boundary proofs are unique. For 4.10, `extendHom` uses b as the section and checks the path boundary after transporting along its section equation. These particular proofs exploit discrete identity.

For [RS v5 Theorems A.17–18](https://arxiv.org/pdf/1705.07442v5#page=74) a different verification remains. In a target model establish the link between contractible fibers and acyclic fibrations, verify preservation by the Leibniz exponential against the chosen shape inclusion and by the pullback defining extensions, then provide coherent choices compatible with substitution. A strict interpretation of syntax or an applicable initiality theorem is a further obligation. The checks in sets do not discharge these steps for Reedy fibrant bisimplicial sets. In particular, relative function extensionality stays a separate assumption in the internal development.

## Reproduction

Run `lake build` and `lake env lean Checks.lean` from this package. The audit reports at most `propext`, `Classical.choice` and `Quot.sound`. The tree evaluator uses classical case analysis. The typed operations and the local permutation example require at most `propext` and `Quot.sound`.
