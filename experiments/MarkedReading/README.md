# Reading diagrams with markings

Given a family K over a and a section l, suppose K(b) has
a contraction at l(b). A diagram t : Π i, K(i) → u(i) and
a mark r : t(b,l(b)) = x give a diagram in the family
B(i) of [BasedValues](../BasedValues/). Its value at i,w has
first component t(i,w). The label for p : b=i uses J on p.
At reflexivity it transports the mark via the action of t(b)
on the chosen contraction.

[Examples](Examples.lean) checks the two evaluations along any
section w of K, including the proof field. Evaluating the lifted
diagram and applying [collect](../AnchoredSections/) recovers
the original marked reading by computation. Starting with an
arbitrary B-valued diagram, projecting the values and using its
reflexive mark at l(b) gives the same reading as collection.
This second equation requires naturality of the marks along a
path in K(b). The proof uses J with the ap computation at
reflexivity. The comparison of sections is used here without
assuming that the space of labels is a proposition.

For K(i) the principal segment, these equations compare two ways
to evaluate a vertical triangle. Returning to a triangle with a
specified boundary still requires the short-edge and diagonal
comparisons.
