# Natural Yoneda pilot

The fixed-pair implementations and corepresentability experiment are recorded
at `93a75b4`. The package now builds the
[production sources](../../formalization/NaturalYoneda/README.md) directly.
[FlatCore](NaturalYoneda/FlatCore.lean) stays here as an independent experiment.
It treats maps from Kan parameters, with substitution, counit and comultiplication.

## Review of stage 1

The map on each right mapping space alone supplies no coherence between
presheaves. Lifting the universal cylinder on the fixed-source arrow category
gives one map over the whole presheaf category. Its component agrees up to
homotopy in the actual fiber with evaluation of the interpreted action on the
literal identity. This supplies HTT 5.1.5.2 for a small quasicategory. The
dependency audit requires the transferred §8 and §9 results and excludes the
HCFP proof of that lemma. The construction still fixes the index. Varying it
requires the twisted-arrow geometry as well.

Run `lake build` and `lake env lean -j1 Checks.lean` here.

## Review of stage 2

For both moving arguments use the actual classification of twisted arrows twice.
The source functor classifies arrows of `A`, and the mapping family classifies
arrows of the large quasicategory `P(A)`. The value-universe lift is removed
by an isomorphism of pullbacks before reflecting the comparison. In
`NaturalYoneda.naturalEvaluation` one map over `Aᵒᵖ × P(A)` remains a geometric
weak equivalence after every change of base, including mixed simplices.

This route uses HCFP's `areHomotopic_presheafYonedaRestriction`, whose proof
already uses the external free cocompletion theorem. Stage 3 must therefore
avoid invoking this result when establishing density from stage 1. The
existence of the simultaneous comparison here leaves its normalization
against the particular pointwise action in stage 1 open.

## Review of stage 3

Use the essential image, so that the classified embedding need only agree
with the printed one up to natural equivalence. Pull each input cone back
to arrows out of a representable, compare over the cone by stage 1 and
test its colimit after each evaluation. A cofinal change of index then
gives density for the actual embedding.

The proof of free cocompletion uses the printed instance of this density
result in the colimit-preservation-to-Kan direction. HCFP supplies the
reverse direction and existence of extensions. These imports bring their
own proofs of evaluation corepresentability and full faithfulness. No
step invokes the simultaneous comparison of stage 2. See
[the audit](../../formalization/NaturalYoneda/Checks.lean) for the
different dependency boundaries.
