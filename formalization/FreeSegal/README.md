# Free parameters in the split Reedy model

This package connects [OpenReedy](../OpenReedy) to the primitive proof
comparison in [SegalParameter](../SegalParameter). The public namespace
is `RSTT.Simplicial.Split.FreeSegal`. Run `lake build` and
`lake env lean Checks.lean` here. The checks audit axiom dependencies
and inspect the bodies of the comparisons and their inputs.

## RS 5.5

For any bisimplicial set `E : Double` and a proof
`h : IsReedyFibrant (obj E)`, [Comparison](FreeSegal/Comparison.lean)
proves

```lean
segalSpace h : Nonempty (predicate h).Value ↔ IsSegalSpace (obj E)
```

[Assignment](FreeSegal/Assignment.lean) gives the free declaration the
display E → 1. The input is the empty assignment. It needs no chosen
point of E. The left side is the interpretation of the actual
`Segal.isSegal X` formula at this input. The right side is HCFP's
predicate. Neither condition of completeness nor a universe of codes
is needed.

[Constructors](FreeSegal/Constructors.lean) identifies the five local
operations for every admissible table. [Diagrams](FreeSegal/Diagrams.lean)
derives restriction by opening a section, reindexing along the inclusion
and abstracting again. The two sections in `sections` come from applying
the classifying realization to the primitive proofs of RS 5.5.
`recover` compares them with the direct reading. The final equivalence
concerns inhabitation. It gives no inverse laws for the two sections.
For a mixed occurrence of any declaration, `atOccurrence` gives the
restriction criterion over its parameter diagram.

## Dependent transport in §8

[Families](FreeSegal/Families.lean) extends X by a family P with one
argument. It realizes any Reedy fibration E → X over fibrant X and
checks its display after substitution. Covariance is a separate input.

Given a syntactic covariance witness, an edge and an input above its
source, [Transport](FreeSegal/Transport.lean) reads the edge and chosen
lift as actual sections over the line. The family for the lift is pulled
back along the graph of the edge. [Ends](FreeSegal/Ends.lean) compares
the four endpoints by restricting to vertex shapes. In particular the
last endpoint is the reading of `Covariant.act`.
[Reindex](FreeSegal/Reindex.lean) uses one pair of sections for all
mixed substitutions. [Paths](FreeSegal/Paths.lean) interprets the unit
and composition laws as sections of the vertical path family. Composition
retains the internal Segal and relative function extensionality witnesses.
For a supplied triangle, `triangleLaw` needs only the latter in addition
to covariance and the input.

The comparison starts with derivations in the assigned language.
Producing covariance from external left fibration data and interpreting
the resulting transport in a different presentation of ∞-categories
are further tasks.
