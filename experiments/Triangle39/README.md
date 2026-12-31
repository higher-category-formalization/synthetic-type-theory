# Extending a triangle across the square

The [integrated modules](../../formalization/FlatParameters/FlatParameters/Triangle39.lean)
extend the family along (i,j) ↦ (i ∨ j,j). Restriction to the triangle
recovers the source via a path. The short sides use the same middle
vertex. The top comparison transports along an explicit path in the
triangular set.

The pilot checked the geometric comparisons separately. The full
[client](../TriangleAssembly/Examples.lean) checks their use in the
construction of the preserving map. See [the assembly](../TriangleAssembly/)
and [the square calculation](../AdjustedTransport/).
