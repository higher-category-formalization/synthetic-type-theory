# Open parameters and a Tarski display

> **Historical experiment.** The generator uses earlier Git trees that are absent from this snapshot. The regeneration instructions and results below document the original run.

[Research goals](../../research-goals.md) · [Point comparison](../PointComparison/Evaluation.md)

## What a parameter provides

A theorem taking `c : IsType B Γ A` works for every A expressible in its
syntax. To instantiate A by a freely chosen model object, a signature can
provide a fresh type symbol. A family varying over that object requires a
second symbol over the first. Quantifying over codes *inside* the theory
requires an additional type whose elements name types and a decoding
operation. [RS Remark 2.5](https://arxiv.org/pdf/1705.07442v5#page=12)
and [Remark A.19](https://arxiv.org/pdf/1705.07442v5#page=74) explain why
many arguments can use the first approach.

[The patch](Parameters.patch) extends a copy of the ordinary layer in the
A + E experiment with annotated J. The same two raw constructors cover
two inputs.

| Display i | domain i | fiber i a |
| --- | --- | --- |
| parameter n | an open type Xₙ | an open family Yₙ(a) with a : Xₙ |
| codes | U | El(a) with a : U |

The added rules form both types and derive fiber equality from
judgmental equality of arguments. Only U has a distinguished term
`unitCode` with the further equation El(unitCode) ≡ unit. The parameters
may be empty and have no introduction rule. No term names U itself.

## Structural test

The generated `ParamTheory` modules check renaming, both substitutions,
weakening, regularity, conversion, congruence of related assignments and
the [three-stage comparison proof](../PointComparison/Evaluation.md#from-e-to-c).
The displayed comparison (2.2), (*) and shape evaluation congruence E
are available. There is no primitive `pointOn` in these derivations.

For the El(c) case in `Comparison.formation`, stage 1 compares c
at the fixed type U. Its only type comparison premise is reflexivity
of U, obtained by reindexing the original typing of c and applying
regularity. Congruence then compares the two decoded fibers. The
same argument applies to Yₙ. It permits the ordinary telescope to
depend on the compared point. This proof uses equality of codes and
requires neither a reflection rule nor injectivity of El.

[Probe](Parameters/Probe.lean) checks the term λA.λx.x at Π A:U, El(A) → El(A),
its specialization to unit through both directions of conversion and
the parallel construction for an open display. A section of codes on
a shape yields a family over that shape. `underElement` replays the
general comparison under an extra declaration in a varying fiber.

## Model parameters and sizes

[Displays](Parameters/Displays.lean) assigns arbitrary sets and families
to open symbols. The code and decoding levels are separate.
`Open.along_comp` and `Assignment.subst` check strict reindexing.
`withTypes` places a family from level u alongside all Lean types at u
by lifting its base to level u + 1. Pulling it back recovers the original
family. A `Classification` supplies names and fiber isomorphisms.
`unclassified` proves that the minimal unit computation alone cannot
even guarantee a name for a two-element fiber.

The [restriction comparison](Parameters/Change.lean) turns a commuting
square with invertible horizontal maps into isomorphisms of every fiber
and every space of strict fillers. It transports the condition that all
fibers are contractible. Two applications are checked.

- `Classification.square` transports dependent sections and boundaries
  along the chosen decoding isomorphisms.
- [Horn](Parameters/Horn.lean) uses the interpretation of Λ²₁ ⊆ Δ² for
  any model of the simplicial tope laws. The levels of the horn, triangle
  and family are raised independently with ULift. The restriction
  criterion of [RS 5.5](https://arxiv.org/pdf/1705.07442v5#page=24) in
  sets is invariant under this change. [Examples](Parameters/Examples.lean)
  tests failure of that criterion for predicates on the three-element
  interval. Only one of two extensions of the empty predicate holds at
  the middle diagonal point. Naming the family or lifting it preserves
  the failure.

The set calculations concern the new operations and restriction maps.
Interpreting the entire extended derivation family, comparing an internal
Segal witness to a Segal space, and interpreting 4.6 in a Reedy model
are separate tasks.

## Design implications

Use open displays first for transfer experiments with an arbitrary type
and a family. Record the interpretation of each display in the model
input. The present grammar tests only one argument per parameter and a
fixed countable supply. A general signature would require typed arities
including point parameters. A future internal universe needs closure
rules with explicit size hypotheses. In particular a judgmental rule
decoding a Π code to a Π type would require the proof of
`Derivation.familyEquiv` to reconstruct domain and codomain families
during conversion. The unit equation tested here avoids that issue.
There is no rule of resizing, cumulativity or univalence in this test.

## Reproduce

Run in this directory with Lean 4.36 and the historical commits available.

```sh
python prepare.py
lake build
lake env lean Checks.lean
```

[prepare.py](prepare.py) uses the generator pinned at `53e37c5`, including
J at `b2029b9`. It rewrites the ordinary namespace into `RSTT.Parameter`
and applies the patch under the ignored `generated/` directory. The
cube, tope and shape dependencies come from the local Foundation package.
The baseline files stay unchanged. [Checks](Checks.lean) excludes the
other ordinary derivation families and primitive pointOn, checks key
declarations and audits both new namespaces. The run checked 2,104
declarations and permitted only `propext` and `Quot.sound`.
