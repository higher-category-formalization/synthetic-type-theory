# Triangles of sections over principal segments

Let B : I → U be pointwise Segal, K(i) the principal segment
below i and Z = Π i, K(i) → B(i). The trace of x : Z is

    r(x)(j)(i) = x(i)(j ∧ i).

For x,y : Z the input to composition is a path
r(x)(1) = r(y)(0) of **sections**. The conclusion consists of

* H : Δ² → Π i, B(i),
* pointwise agreement on 01 with r(x) and on 12 with r(y),
* z : Z with pointwise agreement on the diagonal with r(z).

## Evaluation

[DiagramMatch](../../formalization/FlatParameters/FlatParameters/DiagramMatch.lean)
translates the given path along the two endpoint paths of the cut.
Apply [CutComposition](../CutComposition/) to obtain the family F.
Set H(t)(i) = F(i)(t) and z(i)(k) = F(i)(diagonal(k.1)).
The clipping law is needed to compare F(i)(diagonal(j)) with
F(i)(diagonal(j ∧ i)). It is used exactly for the third side.
Each of the three paths of sections uses function extensionality.

[Examples](Examples.lean) checks the specification with the actual
shapes, edge inclusions and cuts. The witness is an arbitrary
segment diagram. For the return criterion in [CutInterval](../CutInterval/)
one must still pass to marked vertical edges and identify the two
ends of a composite at the given boundary.
