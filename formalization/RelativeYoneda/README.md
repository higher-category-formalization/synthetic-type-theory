# Relative Yoneda and local hypotheses

Run `lake build` and `lake env lean Checks.lean`. The checks audit all declarations
in this library and follow selected proof bodies into the internal Yoneda proof.

## Stage 1 review

* `Point` proves the fibration part separately from weak equivalence. Restriction
  of vertical mapping spaces over a base along a mono is a Kan fibration for any
  Reedy fibration. Restricting to a vertex computes the actual strict fiber via
  an isomorphism. The two HCFP evaluations therefore lift against **all**
  monomorphisms by the transferred weak equivalences in ReedyYoneda.
  Use `RelativeYoneda.arrow a hX hp` for a Reedy fibrant base and
  `RelativeYoneda.join a hX hp` for a complete Segal space. Neither asserts
  that the arrow object is left fibrant over an arbitrary fibrant base.
* `Extension` works for any simplicial map with this lifting property.
  `sectionAt` respects a prescribed partial section, `choicePath` compares
  lifts over the same base and `choices` makes the space of solutions to a
  fixed relative problem contractible by all-mono lifting. These give the
  choices needed for the next stage without imposing strict composition.
* `Uniform` chooses ordinary weak function extensionality once for a pair
  of local universe displays. Pulling back that witness gives strict
  naturality. `ReadsWeak.move` connects this equality to mixed syntactic
  substitution and `ReadsWeak.unique` compares readings at the same types.
* `Assumptions` interprets a finite dependent list of semantic hypotheses
  followed by any derivation in the extended ordinary context. The result
  `close` discharges a weakened conclusion. The example `extensionality`
  instantiates this construction with two hypotheses used in §9.1. A
  general Real hypothesis guarantees existence locally. Its witnesses need
  not be canonical. Uniformity above concerns the selected weak instance.

The core and its rules are unchanged. This supplies a reusable interpretation
of proofs with explicit premises. It does not turn weak funext into a closed
syntactic term or verify a surface elaborator. The existing evaluation proof
continues to use its local construction. The geometric identification of a
new external map still requires a comparison.
