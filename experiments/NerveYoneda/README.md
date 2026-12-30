# Covariance and Yoneda on ordinary nerves

This experiment uses the ordinary categories and bisimplicial nerves of
`Simplicial`, and the functor and interval operations of `Geometric`.
The namespace is `RSTT.Simplicial.Transfer.NerveYoneda`.

## Stage 1. Start lifts and discrete opfibrations

For an ordinary functor `P : E → C`, `nerve_criterion` characterizes discrete
opfibrations by unique interval lifting with specified start on the ordinary
nerves. `Discrete P` gives chosen lifts of base arrows from any object above
their source, unique even as the target varies. `StartLift p` takes an arbitrary
bisimplicial parameter object W, a map W × Δ[1] → N C and a lift of its initial
endpoint. It returns the unique map W × Δ[1] → N E with that start over the
given map. The universe of W is independent of both categories.

- `Cylinder.square` reads two triangles in a parameterized cylinder to show
  that the arrows from its bottom to a monotone section form a commuting ladder.
- `Discrete.starts` lifts these arrows, then lifts the horizontal arrows.
  Uniqueness and the ladder square identify their targets. The construction
  respects reindexing in both simplicial directions.
- `StartLift.discrete` reads the lift of an ordinary arrow at the identity
  1-simplex, using a single point as parameter. The two round trips
  `Discrete.discrete_starts` and `StartLift.starts_discrete` are equalities
  of the structures, with no choice of witnesses from propositions.

### Assessment

This tests the strict form of the covariance condition underlying RS §8
on a concrete class of displays. Looking only at ordinary arrows suffices
here because every nerve simplex is determined by its vertices and edges.
The reverse argument does not extend automatically to arbitrary simplicial
spaces. In particular, uniqueness in Lean equality does not establish a
comparison with contractible spaces of lifts in a Reedy model. The next
step is to read transport at the terminal endpoint and compare it with the
action of a covariant set-valued functor.

## Stage 2. Fiberwise action and transport

`Family.{u,v,w} C` is a covariant functor to `Type w`. The object and arrow
universes u and v of C are independent of w. The typed homs `Between C x y`
use the original composition of C. `Family.Element` and `Family.Maps` give the
objects and typed homs of the Grothendieck construction. Composition only
requires composable arrows, so this works without decidable equality of
base objects or a default element in each fiber.

- `Family.elementComparison` identifies the full strings in this category
  (objects at **all** vertices, arrows above **all** edges) with
  `Family.total`, which stores a base string and its initial element.
  The comparison commutes with both simplicial actions and the projection.
- `Family.starts` constructs the interval lift on this compressed display.
  `Family.transport_value` calculates the value of its endpoint at every
  parameter simplex by applying the functor to the vertical arrow at vertex
  zero. `Family.transport_map` proves naturality under maps of displays.
- `Family.read_realize` and `Family.realize_read` identify natural
  transformations F → G with actual terms `Families.Sec G.π F.π` over the
  base. Restricting a lifted edge produces naturality of the ordinary
  components. Restricting an arbitrary simplex to its first vertex recovers
  the whole map.
- Given a discrete opfibration L on P, `Discrete.fibers` uses strict fibers
  of the object map. Its action is the target of the arrow extracted from
  the interval lift (`Discrete.starts_action`). `Discrete.comparison` gives
  an isomorphism over N C between N E and the element display of that family.

### Assessment

The comparison works with arbitrary sets in the fibers, even empty ones.
The initial vertex description avoids a second copy of the category library
and keeps the functor universe independent. A map of displays has exactly
the right strength to recover ordinary naturality. This gives a way to test
Yoneda by evaluating an actual section and computing the inverse via
transport. It does not classify higher left fibrations or give a universe
of families in the object theory.

## Stage 3. Geometric Yoneda and transfer

The reference is [Riehl–Shulman v5, §9](https://arxiv.org/pdf/1705.07442v5#page=46).
The following order of proof makes it possible to check which comparison
is used in obtaining the ordinary theorem.

1. `cone x` is the cylinder from the constant x to the projection of
   the coslice, whose component at an object f is f itself. `cone_first`
   calculates that component directly in the bisimplicial object.
2. `Contraction.evaluate_extend` and `Contraction.extend_evaluate` use
   uniqueness of lifts to identify both composites. The former uses
   constancy at the distinguished point. The latter also uses a contraction
   of the parameter object above the given cylinder.
3. Lifting the universal cylinder from the identity supplies this second
   contraction (`contract`, `contract_over`). Its target is the identity
   by the calculation of transport in the representable family.
   `Yoneda.induction_beta` and `Yoneda.induction_eta` give the dependent
   statement of 9.5 for arbitrary strictly lifting displays over the coslice.
4. For 9.1, `Yoneda.restrict` evaluates a map of displays at the identity
   and `Yoneda.extend` transports the input along the universal cylinder.
   `realized_evaluation` and `realized_inverse` compare these operations
   with ordinary evaluation and the natural transformation f ↦ F(f)(a).
   The proofs of `evaluation_inverse` and `inverse_evaluation` transport
   the geometric identities through these comparisons.
5. The same interface gives naturality in the family and the representing
   object, and full faithfulness by precomposition (9.2–9.4). For 9.6–9.8
   an ordinary initial object contracts the nerve, and the identity arrow
   is initial in the coslice. For 9.9–9.10, `representable_iff` characterizes
   pointwise invertible natural transformations by initial elements.
   `Represents.inverseNat` proves naturality of the pointwise inverse.

### Assessment

The ordinary theorem is reusable by importing `NerveYoneda` and using
`Yoneda.evaluation_inverse` and `Yoneda.inverse_evaluation`. It quantifies
over the local interface for ordinary categories and set-valued functors.
The inverse calculation works at all simplices. It depends on the interval
lift of the family, giving a check of the operation used by the synthetic
formula. This establishes the geometric to ordinary part of proof transfer
for this class of models. A sound interpretation of a Foundation derivation
in this geometry and an adapter to Mathlib are separate tasks. The
dependent theorem assumes strict unique lifts over the whole coslice.

## Checking

Run `lake build` and `lake env lean Checks.lean` in this directory. The second
command audits every declaration in the namespace, including private helpers,
allowing only `propext` and `Quot.sound` as axioms.
