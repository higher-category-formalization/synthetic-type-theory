# Factoring the transport through an intermediate height

## Review 1. A marked line ending in a constant family

[Glue36Passage](../../formalization/FlatParameters/FlatParameters/Glue36Passage.lean)
takes a line, a marked section and a map into a fixed fiber.
When the map sends the section to a marked line in that fiber,
stationarity identifies its endpoint values. The given initial
path identifies the first value with the image of the source.
A separate path induction compares images before and after
transport in the input family.

## Review 2. The line at a fixed point

[Glue36Route](../../formalization/FlatParameters/FlatParameters/Glue36Route.lean)
combines both endpoint paths with this calculation. Its first result
works for arbitrary paths from zero to a chosen intermediate point.
The meet operation then supplies the path and its two endpoint
identifications. [Glue36Offer](../../formalization/FlatParameters/FlatParameters/Glue36Offer.lean)
selects these lifts by applying the original choices to lines with
constant first coordinate. This is the same definition of transport
as in the map used by gluing.

## Review 3. Realization of the hypotheses

[Glue36ShiftAt](../../formalization/FlatParameters/FlatParameters/Glue36ShiftAt.lean)
uses the constant-coordinate instance of the shift preservation law.
[Glue36UpperFiber](../../formalization/FlatParameters/FlatParameters/Glue36UpperFiber.lean)
derives the Segal condition at the upper point by applying the
inner-condition test to the constant simplex, and reads off the
Rezk hypothesis. [Glue36Through](../../formalization/FlatParameters/FlatParameters/Glue36Through.lean)
applies the resulting stationarity proof. The shift preservation law
is an explicit input. The height is arbitrary.

[Examples](Examples.lean) checks the open theorem, its use at given
hypotheses, and the computation of the direct endpoint.

```sh
cd formalization/FlatParameters
lake build FlatParameters.Glue36Through
lake env lean -j1 ../../experiments/ThroughTransport/Examples.lean
```
