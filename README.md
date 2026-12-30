# Synthetic Type Theory

This project develops the foundations of synthetic ∞-category theory in Lean. We aim to establish when Rzk proofs are valid in their intended mathematical models and to make the resulting theorems available in ordinary Lean developments.

[Research goals](research-goals.md) · [Lean packages](formalization/README.md) · [Experiments](experiments/README.md)

## Research program

### Type theories and their metatheory

We study Riehl–Shulman type theory (RSTT), the calculi underlying Rzk, modal simplicial homotopy type theory and triangulated type theory. For each theory, we seek a faithful formalization of its judgments, substitution laws and equality rules, together with interpretations in concrete models. We also study translations between theories and the conditions under which they preserve and reflect provability.

### mRsk and soundness

The goal of [mRsk](formalization/MRsk/README.md) is to provide a verified alternative to Rzk based on RSTT. The approach separates elaboration of Rzk-style input from independent checking of the resulting derivations in Lean. Three questions guide the work.

- **Checker soundness.** Does every accepted derivation follow the formal rules?
- **Elaboration correctness.** Does the derivation prove the statement expressed by the source?
- **Semantic soundness.** Does that statement hold in the intended model under the stated assumptions?

For existing Rzk proofs, we investigate which ones can be checked directly and which require a translation or a conservativity theorem.

### Proof transfer

To use a synthetic theorem in Lean, we need to connect the interpretation of its terms to the constructions used in the target library. For instance, after interpreting RSTT in simplicial spaces, we still need to establish how interpreted Rezk types correspond to complete Segal spaces.

We aim to make these comparisons reusable across models, including quasicategories, and to expose the universe bounds, coherence data and mathematical assumptions required by each transfer. Applications include Lean developments of higher topos theory and higher algebra.

## Getting started

The repository contains independent Lake packages. Each package specifies its Lean version in `lean-toolchain`. With [Elan](https://github.com/leanprover/elan) installed, start with Foundation, which uses Lean 4.36.0 and its bundled libraries. From the repository root, run

```sh
cd formalization/Foundation
lake build
lake env lean Tests/Import.lean
```

The [formalization guide](formalization/README.md) lists package dependencies, imports and verification commands. The [experiments guide](experiments/README.md) covers exploratory work and identifies historical tests that require earlier source snapshots. The [research goals](research-goals.md) describe the broader program, including open questions.

## Info

This project grew out of Ryoji Hirayama’s personal research. The Lean formalizations, experiments and research goals were migrated here to continue the work in a public repository.

## License

The original work in this repository is released under the [MIT License](LICENSE). Third-party material retains its own terms. See the [lean-formalizations notice](formalization/CoreComparison/LICENSE-lean-formalizations) and the [source attribution for the sHoTT excerpts](formalization/MRsk/README.md#input-contract). The MIT license granted here does not cover those excerpts.
