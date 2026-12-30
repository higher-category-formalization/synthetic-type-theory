# Sections of the anchored family

The Lean 4.36.0 pilots were checked before promotion to
[FlatParameters](../../formalization/FlatParameters/FlatParameters/).
From that package run
`lake env lean -j1 -DElab.async=false ../../experiments/AnchoredSections/Examples.lean`.

Let a and all values of u be types in one universe. Fix b in a and x
in u(b). The anchored family at i consists of y in u(i) together with
paths y = transport(u,p,x) for every p from b to i. On its sections
[collect](../../formalization/FlatParameters/FlatParameters/AnchorMaps.lean)
keeps the first components and evaluates the marking at b on reflexivity.
The resulting based section is a function f with a path f(b) = x.
The [examples](Examples.lean) expand this map in both statements.

* [AnchorRetract](../../formalization/FlatParameters/FlatParameters/AnchorRetract.lean)
  shows that rebuilding after collection recovers a section. Path
  induction compares individual markings. Function extensionality
  assembles them, first over paths and then over a. This suffices for
  [equality reflection](../../formalization/FlatParameters/FlatParameters/AnchoredSections.lean).
* [AnchorSection](../../formalization/FlatParameters/FlatParameters/AnchorSection.lean)
  proves the other triangle by induction on the based pair. Pointwise
  reflexivity and its basepoint computation give a path of based sections.
* [AnchorEquivalence](../../formalization/FlatParameters/FlatParameters/AnchorEquivalence.lean)
  applies the derived quasi-inverse rule to obtain contractible fibers
  for the specified map. This uses neither uniqueness of identity proofs
  nor Segal assumptions on the family.
