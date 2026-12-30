# Dependent directed lifts

A presheaf experiment for [Riehl–Shulman v5](https://arxiv.org/abs/1705.07442v5),
§§7–8 and Appendix A.27. Use `import Lifts` and open
`RSTT.Simplicial.Families.Covariant`. The dependency on Geometric provides
ordinal arrows over arbitrary parameters. SimplicialModels supplies actual
shape interpretations, split sections and the Leibniz exponential.

## Stage 1 · What the extension represents

Take any map of bisimplicial sets `p : E → A`, base arrow
`f : W × Δ[1] → A` from x to y, and section u over x. The universes
of E, A and W are independent. Equalities are strict equalities of
natural maps.

| Source | Lean declarations | Scope |
| --- | --- | --- |
| 8.1 | `Dhom.endsOver`, `Dhom.term`, `Dhom.ofTerm` | Dependent arrows over f between u and v coincide with elements of the extension along the interpreted Foundation inclusion ∂Δ¹ ↪ Δ¹. |
| 8.2–8.4 | `Lift.pack`, `Lift.forget`, `Lift.term`, `Lift.ofTerm` | The sum over all v is the start-only extension. The inverse laws hold over every W. |
| 8.5, (A.28)–(A.29) | `square`, `Start.compare`, `Start.name_input`, `Lift.term_section` | The display for `faceInSimplex 1 1` is isomorphic, as a map, to E² → A² ×ₐ E. Both names and terms agree under the comparison. |
| A.27 | `lifting`, `wall_a29`, `wall_display` | A lifting test against j is precisely extension of a partial directed lift along j. Taking j to be every rectangle boundary gives the test on the display. |
| §7 | `Discrete.horizontalConstant`, `Discrete.hom_eq` | Evaluation at zero is invertible for every horizontally constant bisimplicial set. The vertical simplicial direction can be arbitrary. |
| 8.18 | `Strict.toEq`, `Strict.idtoarr_toEq` | With a strict inverse to (A.29), a dependent arrow over an identity corresponds to equality of sections. The argument uses no Segal condition on A. |
| Syntax | `Certificate.typed`, `Certificate.applies`, `Certificate.target` | Ordinary lambda and diagram evaluation at both endpoints act as ordinal evaluation. This also computes the endpoint of the underlying line of a chosen lift. |

### Evaluation and limits

The important distinction is between two quantifiers. The wall condition
asks for existence of an extension agreeing with a prescribed lift over a
boundary. `Strict` gives a unique lift for every input and parameter.
`Strict.wall` proves the implication to the wall condition. The converse
would need separate hypotheses. The package
[LiftsComparison](../LiftsComparison) constructs strict witnesses on nerves
and recovers ordinary discrete opfibrations from strict display inverses.

Appendix A.27 takes a Reedy fibration p and uses model category results
to pass between covariance, homotopy pullback and trivial fibration.
Those steps and the interpretation of internal identity types and
contractibility remain open here. In particular the §7 test on a vertical
simplicial set makes no Kan claim. `Certificate` uses the existing typed
diagram fragment on the total space. The dependent extension is interpreted
by the display construction, with its projection and boundary equations
checked separately. A general interpretation of the full dependent syntax
would have to produce these data from formation and typing derivations.

## Stage 2 · Structures transported through the comparison

For a strict covariant display the endpoint of its unique lift is
`Strict.transport`. `Strict.eval` computes it on the underlying shape
diagram by a typed Foundation term. `Strict.target` and `Strict.ofTarget`
identify a dependent arrow to v with equality to that endpoint (8.15).
`DisplayMap.natural` proves preservation under every commuting square of
displays, including every fiberwise map over the identity (8.17).

- `Cone.fill` extends an initial value over any base simplex. It uses
  the map Δ[d] × Δ[1] → Δ[d] from the constant vertex zero to the identity.
  `Cone.initial`, `Cone.unique` and `Cone.natural` check the boundary,
  uniqueness and substitution. For a triangle the three lifted sides
  give `Strict.triangle`, with `Strict.compose` as the specialization to the
  chosen Segal composite (8.16).
- `Horn.fill` extends a prescribed horn over any compatible triangle.
  `Strict.segal` transfers a strict Segal inverse on A to E (8.8). Only the
  latter step uses the base inverse.
- `Based.Object` is the fiber of source evaluation at a global point a.
  `Based.read` and `Based.classify` identify sections of its target map
  with directed arrows from a. `Based.asTerm` and `Based.ofTerm` compare
  these sections with extension terms on the Foundation interval.
  `Box.unique` proves uniqueness of the square prescribing a lift by
  comparing both triangles, using the constant side for the second one.
  `Based.strict` and `Based.action` give covariance and composition
  (8.13–8.14). `Based.homDiscrete` gives strict discrete hom-objects (8.19).
- `Strict.pullback` and `Strict.total` preserve strict covariance under
  substitution along arbitrary base maps and composition of displays.
  `Strict.pullback_transport` and `Strict.total_transport` compute both
  transports. The display parameters can have independent sizes.

### Evaluation

An external display is enough for these examples and gives interpretable
substitution laws before introducing internal codes or resizing. The
construction does not supply an internal universe, a classification of
families, or the interpretation of the syntactic substitution rules for
all dependent types. The equality display in `equalityDiscrete` uses a
strict diagonal. The homotopy interpretation of 8.20 still requires
the identity-type comparison. The next comparison can use
`Based.Object` as the actual parameter object of a representable.

## Stage 3 · Yoneda over the actual based arrow object

`Based.contraction` maps a based arrow f to the family of arrows
s ↦ f(min(s,t)). It contracts the identity section to every object of
the source fiber. `Based.fixed` proves constancy at the identity and
`Based.projection` identifies the projected contraction with the universal
arrow. These are equalities of maps of bisimplicial sets.

`Yoneda.induce` transports over this contraction after any base change
k from the based object. `Yoneda.beta` and `Yoneda.eta` prove the two
inverse laws. Taking k to be the identity gives the dependent statement.
For k the target projection, `Yoneda.extend` transports along the
universal arrow itself. `Yoneda.atTerm` computes its application to
a fixed-boundary extension term with arbitrary parameter W.

The result needs only the strict inverse to (A.29) on the displayed
family. In particular no Segal hypothesis on A enters the contraction.
[LiftsComparison](../LiftsComparison) identifies this source with the
ordinary display of elements and transfers both laws to natural
transformations. This is a proof in the presheaf interpretation of
the operations. Relative soundness of arbitrary Foundation proofs and
the homotopy version for general left fibrations remain independent goals.

Run `lake build` and `lake env lean Checks.lean`. The audit checks the
whole namespace, including private declarations, against an allowlist of
`propext` and `Quot.sound`.
