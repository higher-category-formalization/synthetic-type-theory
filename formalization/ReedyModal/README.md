# Reindexing a fibrant flat display

For a Reedy fibration `p : E → B`, horizontal flattening gives a map
`c(E₀) → c(B₀)` of constant diagrams. Factor this map once as a trivial
cofibration followed by a Reedy fibration. A name `a : Γ → c(B₀)` pulls
back both displays and their comparison. The source is the annotated
extension. The target is a type in the split Reedy model.

* `Introduction.universal` proves levelwise weak equivalence of the comparison
  after **every** change of parameters. Factor the base change, use Reedy
  right properness on the fibration and Kan right properness level by level
  on both displays. Objectwise fibrancy of the original map suffices.
* `Introduction.solvable` forms one lifting problem for a motive and all
  its branch data. The transpose of the branch is part of the parameters.
  The resulting eliminator computes on the comparison map and commutes
  strictly with substitution by `Introduction.beta` and `Introduction.natural`.
* On an absolute resolution of a flat context the first and last evaluations
  are trivial Reedy fibrations. Thus **every** Reedy domain there admits
  uniform backward lifts. `pi_el` and `pi_pull` compute the ordinary name
  of the resulting space and its exact change under substitution.

The proof avoids choosing a functorial resolution for every context.
Reindexing a choice at a fixed display suffices. The factorization does not
supply a small presentation of its middle object. Nor does the existence
of the counit extension imply strict naturality of such extensions.

## Scope of soundness

[Locked](ReedyModal/Locked.lean) realizes the left adjoint to horizontal
flattening using horizontal components at each vertical degree. Locked
sections correspond to sections of the annotated display. This is an
ordinary presheaf lock. Contexts may be arbitrary bisimplicial sets.

[Outer](ReedyModal/Outer.lean) verifies the comparison under an additional
flat lock. This explains the generality of the objectwise hypothesis.
The target of the comparison under the lock can itself fail to be Reedy
fibrant. The unannotated modal type uses a Reedy fibration throughout.

[Soundness](ReedyModal/Soundness.lean) interprets the typed rules for
parameters, substitution, introduction and dependent contextual elimination
at both outer annotations. Families and the underlying substitutions are
parameters in the split model. A term is interpreted by recursion, with
computation and reindexing laws in Lean equality. Applying a contextual
eliminator to an argument is substitution along the graph of its section.
This relative calculus has no rule for checking the type of a raw program
from [Multimodal](../Multimodal/). The latter tests access independently.

[Products](ReedyModal/Products.lean) treats an open dependent space body,
with substitutions of positive and negative expressions and a fresh
positive family. The ordinary domain comes from a resolved flat parameter.

[Parametricity](ReedyModal/Parametricity.lean) realizes a pointed map as
a line in the classifier with a chosen lift. A polymorphic endomorphism
of the generic family preserves this line. The two lifts with common
source yield a vertical homotopy over the target code. Using a constant
endomorphism at the generic point proves that the polymorphic operation is
homotopic to the identity. The result is uniform in parameters. This
geometric instance of directed parametricity does not introduce a universe
constructor into the RSTT syntax.

## Applying the results

Import `ReedyModal` and open
`RSTT.Simplicial.DirectedUniverse.Modal.Resolved`. Run `lake build` and
`lake env lean -j1 Checks.lean` in this directory to check the package.

| Given | Use | Conclusion |
| --- | --- | --- |
| A derivation `t : Rules.Derivation A` | `Rules.sound t` | An actual section of `A` |
| A branch over the annotated extension | `Rules.beta`, `Rules.beta_flat` | Pulling the interpreted eliminator along introduction gives the branch section |
| A map of parameters | `Rules.sub_elim`, `Rules.sub_elim_flat` | Eliminating the reindexed branch agrees with reindexing the result |
| A resolved flat base, domain code and an open body | `Products.decode`, `Products.substitution`, `Products.natural` | The ordinary product code, simultaneous code substitution and change of base |
| An endomorphism over the space classifier | `Pointed.polymorphic_identity` | A vertical homotopy over the classifier to the identity |

For the counit on complete Segal spaces, use the downstream
[CoreComparison](../CoreComparison/README.md) package. The
[client example](../../experiments/CoreComparison/Use.lean) takes
the default replacement `resolve X`.
