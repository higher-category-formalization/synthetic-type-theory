# HCFP integration experiments

## Stage 1 · Comparing lifting problems

We used Lean 4.36.0 with HTT 93779082, lean-formalizations add9228c and
Mathlib fc4f59e5. This combination is available together and the full
pins are recorded in the Lake manifest. The dependency build includes
BisimplicialReedyInjective, BisimplicialReedyTrivialLifting,
ReedyLeibnizCotensor and YonedaEvaluation. Only the modules in use are
imported. No global model structure is installed.

Horizontal is the first coordinate. The comparison through uncurried
diagrams is fully explicit. The representation of a presheaf returns
via a natural isomorphism, whereas reading back a Double is strict.
Square fillers go in both directions. The boundary test uses the
union of both faces including dimension zero. The isomorphism on
representables uses the universe lift in Mathlib's standard simplex.
The proof for all monomorphisms reuses HCFP's cellular filtration.

The experiment built successfully. The seven entry points in Checks.lean
require only propext, Classical.choice and Quot.sound. Choice is allowed
in this downstream development. Foundation keeps its original audit.

### Review

The existing Weighted.MatchingTest detects a **trivial** Reedy fibration.
An ordinary fibration instead uses vertical horns. This distinction matters
for the next stage, where formation needs the latter. Keep the diagram
comparison and the lifting theorem independent of HTT's existence proof.
Use the same category and the local model only when a claim needs
model-category structure. Retain the elementary presheaf proofs as the
common input to the two presentations.

## Stage 2 · Dependent extensions

The power comparison is natural in the weight and in the family.
The actual parameter presheaf is used as the pullback corner. Under
the exponential isomorphism its arrow is HCFP's Leibniz cotensor.
This keeps the base and boundary projections identifiable. The
classification map of a boundary commutes with context change. Pulling
back along this map gives a Reedy fibration for every simplicial RSTT
shape inclusion. Boundary evaluation and reindexing of terms hold as
equalities of natural transformations.

### Review

The closure result required for formation in RS A.4 holds for the
horizontal weights of the syntax, at arbitrary ambient universe u.
There is no complete Segal or fibrant-base assumption. The general result of A.4 covers
arbitrary bisimplicial monomorphisms. A trivial input fibration gives a trivial output.
The analogous statement for an acyclic weight is also useful.
No appeal to the CSS-only acyclicity lemma is needed.

The parallel experiment also established the vertical horn test and
connected both small-display classifiers to HCFP. Applying the closure
theorem to the generic map gives same-level extension codes with
boundary, substitution and beta/eta laws. Fibrancy of the universe of
codes and its univalence are separate issues. Keep universe-specific
results experimental and promote the comparison of displays.

## Stage 3 · Comparing the external conditions

The third experiment tested the following statements in a single
Reedy model structure supplied by HTT. See [RS Appendix A](https://arxiv.org/pdf/1705.07442v5#page=75).

- For any Mathlib bisimplicial set, the HCFP Segal condition is equivalent
  to Reedy fibrancy together with triviality of the (A.22) fibration.
  The comparison uses both the weighted horn calculation and the actual
  Foundation inclusion of the inner horn.
- For a Reedy fibration, the HCFP left fibration condition is equivalent
  to triviality of the initial endpoint corner. The proof uses the prism
  and cancellation arguments in every dimension. The same equivalence
  holds for the display with base arrow and source in (A.29).
- For a Reedy fibrant base the endpoint square (A.28) is homotopy
  cartesian exactly for left fibrations. This step uses the model
  structure. The preceding corner test works over arbitrary bases.
- For an arbitrary bisimplicial mono the Leibniz cotensor satisfies
  [A.4](https://arxiv.org/pdf/1705.07442v5#page=65). Evaluation in
  the outer direction reduces the pushout product to Kan–Quillen.

### Review

The two-colour example in `Pilot.NonStrict` has a lift against every
mono. The start map has two distinct lifts of the same input, ruling
out a strict inverse. Use trivial fibrations for the general comparison.
Retain strict calculations for nerves where they give actual equalities.

Promote the comparison theorems including the initial face calculation.
Keep HTT-specific model-category proofs in a separate package. The
classifier experiment reduces fibrancy of codes to the extension of
small Reedy families over each generating wall. That extension problem
is open here. Keep these conditional universe results in the pilot.
The abstract interpretation and the identification of internal
contractibility with geometric triviality require further work.

## Running the integrated experiment

Run `lake build` and `lake env lean Checks.lean` here. The
[diagram](../../formalization/Diagrams/), [Reedy](../../formalization/Reedy/)
and [model](../../formalization/ReedyModel/) libraries supply the proofs.
The pre-integration pilot for stage 3 is preserved at `005015a`.
[UniverseBridge](../../formalization/SpaceClassifier/UniverseBridge.lean), [Classifier](../../formalization/SpaceClassifier/Classifier.lean) and
[NonStrict](Pilot/NonStrict.lean) remain downstream tests of those libraries.

## Further check of A.17

The pilot proved both directions of the geometric contraction criterion
using a relative path object. The retract argument removes a possible
fibrant-base requirement. The elimination equation follows from a
single lift. Triviality of a display survives the boundary pullback.
These inputs were checked at `9e65dd2` and integrated into
[Path](../../formalization/ReedyModel/ReedyModel/Path.lean) and
[Acyclic](../../formalization/Reedy/Reedy/Acyclic.lean). The construction
of a substitution-stable operation remains a separate problem.

[Terms](Pilot/Terms.lean) compares the diagram interpretation of the
5.5 restriction with the HCFP Segal condition. It also relates the
relative lifting of arrows on rectangle walls to the HTT homotopy
pullback condition. Both tests use one local model at a chosen level.

The canonical Lean sources for the classifier and universe bridge now live in [formalization/SpaceClassifier](../../formalization/SpaceClassifier). This experiment builds those same modules and retains its own checks.
