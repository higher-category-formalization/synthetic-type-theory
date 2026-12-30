# Enriched base change for marked unstraightening

## Stage 1. Restriction of diagrams

For a map of simplicial sets `t : T ⟶ S`, the restriction functor acts on
the enriched end by selecting the components at the image objects.
[DiagramRestriction](../../formalization/Straightening/Straightening/DiagramRestriction.lean)
checks the compatibility with the two end maps and with enriched
identity and composition. [DiagramPullback](../../formalization/Straightening/Straightening/DiagramPullback.lean)
specializes this to coherent realization. The formula
`diagramPullback_proj` applies to the entire sharp mapping simplicial
set. Projective fibrancy is preserved by restriction, using that
projective fibrations are objectwise and the terminal object is
preserved by the right adjoint.

## Stage 2. The original comparison on arbitrary families

[AmbientPullback](../../formalization/Straightening/Straightening/AmbientPullback.lean)
pastes the marked straightening comparison unit with the comparison
for a map to a point. Uniqueness of the maps to the point on the base
and the label category identifies the ambient projections. This controls
the first component of the tensor comparison. Naturality of the unit
controls its second component.

[TransposedAction](../../formalization/Straightening/Straightening/TransposedAction.lean)
and [PullbackFamily](../../formalization/Straightening/Straightening/PullbackFamily.lean)
compare the corresponding transposes under the marked adjunction.
The restricted counit is the original unit followed by the restriction
of the counit composed with straightening of the first projection.
This establishes the first-projection identity for the actual
unstraightening action. [PullbackNaturality](../../formalization/Straightening/Straightening/PullbackNaturality.lean)
checks the other projection in the slice and applies pullback uniqueness.
Thus `pullbackIso_inv_family` holds for every parameter `K` and every
map from `K` into a diagram mapping object, with no fibrancy hypothesis.

## Stage 3. Integration and independent use

The package targets through `Straightening.PullbackNaturality` built
successfully. A separate client importing that module composed restriction
along two successive base maps. Two applications of `diagramPullback_proj`
recover the component at the composite image for a parameterized map.
The same client restricted a projectively fibrant diagram twice and
recovered projective fibrancy in the last diagram category.

The axiom reports for `diagramPullback_proj`, `diagramPullback_fibrant`
and `pullbackIso_inv_family` contain only `propext`, `Classical.choice`
and `Quot.sound`. This result concerns the enriched naturality of the
given comparison over each base map. Coherence as the base maps vary
requires additional arguments.
