# When is the flat counit an equivalence?

For a Reedy fibrant simplicial space X, choose an absolute replacement
R of its horizontal flattening. Let e from R.total to X be any extension
of the presheaf counit. In `RSTT.FlatCriterion` the assumptions are

```lean
(hx : Fib (terminalMap X)) (R : Flat X)
{e : Double.Hom R.total X} (he : e.comp R.unit = OpenCodes.Geometry.forget X)
```

* `groupoidal_iff` identifies a levelwise weak equivalence of e with
  X being a groupoidal complete Segal space. Forwards, the composite
  with the unit exhibits a homotopically constant X. Backwards,
  [CoreComparison](../CoreComparison/) already proves the result in
  horizontal degree zero. Naturality and the degeneracy maps in the
  two groupoidal complete Segal spaces give every higher degree.
* `ends` obtains trivial Reedy fibrations at both endpoints.
  `null_iff` tests I-nullity by the actual constant-line map
  X → X^I. For the reverse implication, the source comparison of
  (A.29) for X over a point is a fibration. Its composite with the
  projection to the initial point is evaluation at zero, whose
  section is the constant-line map. Two-out-of-three gives a trivial
  source comparison and hence the groupoidal criterion.
* `discrete_iff` uses the transfer of both implications of RS 10.10
  in [RezkGeometry](../RezkGeometry/) to identify this condition with
  inhabitation of the interpreted `isDiscrete` at the free type X.
  `interpreted` also reads the equivalence predicate of the actual
  counit in the split model.
* `canonical` proves that the test is independent of the choice
  of absolute replacement and the chosen extension. This does not
  give strict naturality of such extensions.

No initial Segal or Rezk hypothesis on X is needed. The equivalence
concerns the absolute modality and one type at a time. An axiom
quantified in a modal context requires its own substitution argument.

Run `lake build` and `lake env lean -j1 Checks.lean` in this directory.
