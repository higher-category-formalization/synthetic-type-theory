# From id-hom to the constant HCFP arrow

`import MRskTransfer` exposes the interpretation of the checked excerpts
and a comparison in the ordinary HCFP interface. With
`LeanFormalizations.CompleteSegalSpaces` and its
`YonedaArrowComparison` namespace open, the use site is

```lean
example {X : BisimplicialSet.{u}} (h : IsReedyFibrant X) (a : Vertex X) :
    MRsk.Pinned.idHom h a = constantArrowPoint X a :=
  MRsk.Pinned.idHom_eq h a
```

Reedy fibrancy suffices for this comparison. The type
parameter is interpreted by X. The reader uses classical choice to
extract a section and determinacy to compare readings. These are
noncomputable definitions in Lean.

## Proof structure

1. [Identity](MRskTransfer/Identity.lean) takes the term derivation
   from a verified source. `Verified.typing` rewrites its type by
   the diagonal substitution formula, keeping the actual term.
2. [Geometry](MRskTransfer/Geometry.lean) supplies a legal environment
   for any generalized point y from W to X. `Geometry.existsSection`
   applies `Open.openTerm` and the named extension. `readLine` uncurries
   the resulting section. Both endpoints are recovered using typing
   alone. `readLine_eval` uses `Open.Ext.openSection`.
3. `Geometry.readSection_congr` interprets the checked judgmental equality
   and uses uniqueness of evaluation in the same family. Only now do
   we compare with the reading of Segal.identity. `Verified.line_eq`
   says that the interpreted line is y after projection from W × I.
4. `Verified.vertex_eq` restricts the line to the rectangular test in
   bidegree (0,0). The source equation forms a point of the fixed-source
   fiber. The cylinder comparison uses the injective reading of that
   fiber, `read_identity` and `constant_form`.
5. `Verified.arrow` changes presentation to the native HCFP vertex and
   `Verified.arrow_eq` transfers the comparison. `Pinned.idHom_eq`
   specializes this result to the three checked excerpts.

The [core](../MRsk/README.md) supplies the pinned certificate.
See the [Lake consumer](../../experiments/MRsk/MRskConsumer.lean) for a downstream example.
Run `./verify.sh` here for a warning-free build, the [audit](Checks.lean)
and independent per-module kernel replay. The audit traverses definition
and proof bodies, including opaque proofs. It tracks the interpreted
point back to the pinned input and open soundness, and rejects direct
use of the comparison target in its construction. It checks the proof
of the equality separately. Dependency checks are regression tests.
The Lean judgments supply the mathematical proof.
