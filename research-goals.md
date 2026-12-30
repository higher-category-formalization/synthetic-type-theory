# Research goals

The goal is to formalize the foundations of synthetic ∞-category theory in Lean, establish the validity of Rzk proofs in their intended mathematical models, and make the resulting theorems available to ordinary Lean developments.

## Existing theories and their metatheory

Faithful formalization of the published theories and their metatheory is a mathematical goal in its own right. The scope includes Riehl–Shulman type theory (RSTT), the calculi underlying Rzk, modal simplicial HoTT, and triangulated type theory.

- Formalize the judgments, substitution laws, and equality rules of each theory.
- Construct interpretations in concrete models and prove soundness under explicit assumptions.
- Study translations between theories and the scope of conservativity results.
- Formalize constructions of universes classifying spaces and ∞-categories.

## Soundness and mRsk

The aim is to develop mRsk as a verified alternative to Rzk based on RSTT, with soundness relative to Lean. One candidate design uses an elaborator to turn Rzk-style input into RSTT derivations that Lean can check independently.

The verification covers three distinct claims.

- **Checker soundness.** Every accepted derivation is valid under the formal rules.
- **Elaboration correctness.** The derivation proves the statement expressed by the source.
- **Semantic soundness.** The derived statement holds in the intended model.

For existing Rzk proofs, determine when direct verification suffices and when a translation or conservativity theorem is needed.

## Proof transfer

The goal is to interpret synthetic proofs in multiple mathematical models and make the resulting theorems available in ordinary Lean developments.

**Models of type theory** interpret the judgments and rules of a type theory. **Models of (∞,1)-categories**, such as complete Segal spaces and quasicategories, provide concrete ways to represent (∞,1)-categories. Proof transfer requires a mathematical comparison between the interpreted synthetic notions and their counterparts in the chosen model of (∞,1)-categories. Establishing this correspondence is itself a research objective.

For example, interpreting RSTT in a model based on simplicial spaces and identifying the resulting interpretation of Rezk types with complete Segal spaces are distinct mathematical tasks.

- Support explicit selection and instantiation of semantic models, including their universe parameters and mathematical assumptions.
- Prove reusable comparison theorems relating interpreted types, operations, and maps to their counterparts in existing Lean libraries.
- Provide model-specific Lean modules so that transferred theorems can be imported and applied in ordinary proofs, including developments in Mathlib and Lean formalizations of Higher Topos Theory and Higher Algebra.
- Investigate how much of model instantiation, universe management, and transport along comparison theorems can be automated.

## Criteria for choosing foundations

- **Mathematical scope.** Assess support for presentable ∞-categories, ∞-topoi, higher algebra, and eventual applications to condensed mathematics.
- **Size.** Relate universe polymorphism and changes of size to Lean's universe hierarchy.
- **Proof burden.** Identify which coherence data mathematicians must supply in individual proofs and which can be derived once and reused.

## Formalization

The [Lean packages and build instructions](formalization/README.md) describe the current implementation. The goals above include open research questions. No compatibility with C1 is required.
