# Independence of vertical choices

## Experiment

For equal families on the cylinder the path motive quantifies over the
second choice of lifts. At reflexivity, Lemma 31 identifies two such
choices. Applying the record map produces the path of diagrams. Only the
initial family requires the Rezk and triangle hypotheses.

## Integration

The five modules through `Diagram38SameName` passed the formal build.
`targetExt` uses uniqueness of the two names and of preservation to lift
an equality of diagram components to the whole target. Given any name
of a family, `fromName` starts at the family actually decoded from that
name. This supplies the four tests at the needed end of the decoding
path, without an additional assumption on the named family.

## Downstream use

`Examples.lean` compares the name with the record formed using a
different coherent choice. `Checks.lean` audited 16,470 declarations
for nonstandard axioms and checked three dependency lists.
