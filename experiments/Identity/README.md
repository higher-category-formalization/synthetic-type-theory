# Two presentations of based identity elimination

> **Historical experiment.** The generator uses earlier Git trees that are absent from this snapshot. The regeneration instructions and results below document the original run.

Both variants start from system C at `b07eda4`. The two experiments
compile the entire ordinary layer with a new derivation constructor for
each of elimination, congruence and computation. No copy imports live
Foundation. The first patch gives the erased version. The second changes
only raw syntax, its algebra and the terms appearing in the rules.

## The common rule

Write R for Π(y : A) Π(p : Id A a y) C(y,p). Given formation of R,
a : A and d : C(a,refl a), the eliminator has type R. Its applications
to a and refl a compute judgmentally to d. This is ordinary based path
induction with two Π introductions absorbed into the eliminator. In the
opposite direction, applying the eliminator twice gives the dependent
rule, as checked by `Derivation.applyJ`. This convention uses the existing
Π congruence, application and conversion rules. There is no identity
reflection, K, uniqueness of identity proofs, or function extensionality
in this change.

`jEq` compares R with R′, a with a′ and d with d′. It records domain and
base-fiber conversions so regularity can type the right side before the
related-substitution proof. The latter reconstructs these conversions
from the induction hypotheses for a and d. In particular the motive
comparison descends through both Π binders. `Ty.atPath` substitutes the
endpoint under the path binder, then the path. Its substitution and
point action laws are checked independently of typing.

## Result and decision

| Test | Erased | Annotated |
| --- | --- | --- |
| Raw term | j d | j R d |
| Syntax induction | Terms before types | Mutual recursion and induction |
| Identity, composition, renaming, mixed substitution | Pass | Pass |
| Change of base, left weakening and (*) through a suffix | Pass | Pass |
| Regularity including (2.2) and pointOn, context conversion, typed simultaneous substitution | Pass | Pass |
| Congruence for related assignments, §3 and §4 regressions, namespace axiom scan | Pass | Pass |
| Recover both binder domains and the motive from the raw node | No | Yes |

`Loops.lean` uses d and q of type Id A a a. Taking C(y,p) to be either
Id A a a or Id A y y gives the same result type at (a,q). Both checks
include judgmental β. In the erased copy the two applications have
literally the same syntax (`collision`). The parallel groupoid probe
in [Motives.lean](../Semantics/Semantics/Motives.lean) explains the
semantic cost. With noncommuting loops the two actions on d are the
identity and conjugation by q. The local computation and naturality
requirements can force different values. This is a local test of a
proposed interpretation, with no claim of a full RSTT countermodel.

**Select the annotated node.** A checker can check the telescope and
the base case, then use ordinary application twice. An elaborator may
infer a motive or request one and must retain the elaborated type.
Raw substitution acts on that annotation too. An interpreter using the
erased syntax would have to retain derivation information or establish
that the intended interpretation forgets this distinction. Annotation
addresses this ambiguity only. Coherence for other typing choices and
semantic substitution still require proofs.

## Reproduce

Run `python prepare.py` in this directory with the pinned Git object
available. It restores the tracked files of each disposable copy.
Run `lake build` and `lake env lean Loops.lean` inside **each** of
`Erased/` and `Annotated/`. Both full builds passed (209 jobs each).
The five printed dependencies in each copy are confined to
`propext` and `Quot.sound`. The namespace scan rejects any other axiom.
