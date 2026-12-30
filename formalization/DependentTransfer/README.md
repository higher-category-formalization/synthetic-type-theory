# Dependent Yoneda for fixed-source arrows

Build with `lake build`, then run `lake env lean Checks.lean`. The public API
uses the actual HCFP simplicial spaces. For example, with
`a : Vertex X`, `p : E ⟶ arrows X a`, `hX : IsReedyFibrant X` and
`hp : IsReedyLeftFibration p`, import `DependentTransfer` and use
`RSTT.Simplicial.Split.External.DepTransfer.yoneda hX a hp` for
all-monomorphism lifting of evaluation at the constant arrow.
`section_exists` and `extend` give a section and relative extensions.

## Stage 3 review

A family over a fixed coslice need not come from a family on X.
The signature has two independent nullary declarations D and X, and Q
over D. The ordinary context supplies covariance of Q, a point of X
and a map k from its coslice into D. RS 8.3 pulls Q back internally.
The interpretation of k is an arbitrary external map from the coslice,
transported across the comparison. In particular, setting D to the
actual arrow object and taking its identity gives **any** Reedy left
fibration over that one object. The object is Reedy fibrant. Neither
Segal composition in X nor covariance of the target projection is needed.

Two proofs meet at the same map from a vertical section space to a strict
fiber. The checks follow the bodies of both proofs.

* `along` uses `Dependent.uncurried`, a single Π over Σ, and
  `Pairs.iso` from sum comprehension to iterated comprehension.
* `Curried.along` uses `Dependent.theorem95` with two Π binders.
  `Curried.pack` interprets the packing substitution. The object theory
  proves `dependentEval ≡ evid` by η and the computation at a generic
  section. `readBy` then transfers the reading of the simpler term using
  soundness of judgmental equality. `Probe.twiceAt` computes its value.
* `alongWeakBy` takes either comparison. The same slice square,
  terminal parameter, Kan equivalence test and fibration proof are reused.
  `curriedYoneda` and `yoneda` target literally the same evaluation.
  The API does not require an interpretation, an inverse or a proof that
  a diagram commutes from its caller.

A change of signature required naming the separate ambient display,
its endpoints and the comparison function. These are still explicit
mathematical data. In particular a term checker alone cannot identify
an external API. The reusable parts are the parameter substitutions,
judgmental rewriting, probe calculations and final change of presentation.
No new rule or assumed semantic comparison was added. The theorem concerns
the fixed-source arrow presentation. Transport across a weak equivalence
of coslices with changing dependent coefficients would require additional
base-change results.
