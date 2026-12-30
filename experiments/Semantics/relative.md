# Relative soundness with shape-indexed sections

This note describes the earlier tree interpretation. For unrestricted Foundation derivations and the comparison with all dependent functions, see the [graph interpretation](graph.md).

[Semantics/Relative.lean](Semantics/Relative.lean) proves a conditional set-valued soundness theorem for a fragment of the [Foundation derivation family](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derivation.lean). The Lean namespace is `RSTT.Semantics.Relative`. To check the file from this directory, run `lake build Semantics.Relative`.

## Scope of the theorem

`sound` takes a derivation `d : Derivation B Γ z`, a syntactic check `Supported d`, a model of the additional cube and tope laws, and an assignment `Valid B Γ ρ γ`. It proves `Result ρ γ Γ z` by induction on the actual proof tree. The assignment consists of sorted point values satisfying the faces and ordinary values belonging to the successive interpreted types of Γ.

`Supported` is the original scope, given by `Checks false`. It excludes `piF`, `lam`, `app`, `piEq`, `lamEq`, `appEq`, `piBeta`, `piEta`, `idElim`, `jBeta` and `jEq`. The last three rules use a curried eliminator whose type contains two ordinary products. It recurses through all premises of every other constructor, including conversion and equality substitution. A statement in the smaller language might have a derivation using ordinary Π internally. The theorem applies to the particular checked derivation. There is no conservativity claim. The calculus already distinguishes ordinary Π from extension over a shape with empty boundary. The latter remains available.

`soundJ` uses `WithJ`, given by `Checks true`. It also accepts Π formation and application, their congruences, and all three J rules. Ordinary `lam`, `lamEq`, `piBeta` and `piEta` are still excluded. [The typed interpretation study](identity.md) explains why this is possible for discrete identity.

| Judgment | Checked conclusion at a valid assignment |
| --- | --- |
| Context | Each declaration is formed at the assigned prefix. |
| Type | `Formed` checks identity endpoints, dependent fibers, shape inclusion, and boundary typing as appropriate. |
| Typing | The interpreted term belongs to the subset interpreting the type. |
| Type equality | The two membership predicates are equal in Lean. |
| Term equality | The values are equal in Lean and the left value belongs to the displayed type, hence so does the right. |

## Data and assumptions

* The assumption `M.Models T` concerns only the declared cube and tope laws in their declaring contexts. [Valuation](../../formalization/Foundation/Foundation/RSTT/Models/Valuation.lean) and [Shapes](../../formalization/Foundation/Foundation/RSTT/Models/Shapes.lean) supply soundness for sequents and inclusions.
* `Ground` chooses a pointed set for the unit syntax. The ordinary core has formation and introduction for this type. The singleton gives the usual unit. A larger choice distinguishes the consequences of the present rules from a system with judgmental unit η.
* `Value M G` is a tree with ground values, pairs, constant functions, reflexivity witnesses and shape-indexed families of subtrees. For `M.Carrier : Type u` and `G.carrier : Type v`, the tree lives in `Type (max u v)`. Each type is interpreted by a subset of this common carrier, so type conversion uses equality of predicates. Identity types test equality and contain a reflexivity witness when the endpoints agree. This is a discrete interpretation of identity.
* Raw operations are total. Projections or evaluation outside their specified domain can return the distinguished ground value. Ordinary lambda returns that value. Ordinary application reads the stored output of a constant, and J stores two nested constants. A member of a dependent Π must be constant with its output in every required fiber. This restriction is specific to the fragment and the tree representation.

No ordinary rule is assumed semantically. The printed dependencies of `sound`, `soundJ`, `pointOn_sound` and `Separation.not_constant` are `propext`, `Classical.choice` and `Quot.sound`. Classical case analysis selects the left branch on a cover and tests membership for raw evaluation.

## Where the rules enter

The source numbering follows [Riehl–Shulman v5, §2](https://arxiv.org/pdf/1705.07442v5#page=9).

* `term_ps`, `member_ps` and `fits_ps` commute simultaneous point substitution with evaluation. In particular, `pull_lift` fixes the new point of an extension. `term_sub` and `member_sub` commute ordinary substitution with evaluation. Under extension abstraction, `pullTerms_weaken` ensures that the assigned older variables ignore the fresh point.
* For (2.2), `point_agreement` derives equality of the two resulting context predicates, type predicates and term values from point equality on the given face. This works for a whole dependent telescope. The `point` case of `sound` also proves membership in the specialized type. The `pointOn` case invokes `pointOn_sound` for the added rule in which the generic premise is only available over a shape. This semantic lemma needs the first point to lie in that shape and its value to equal the other point's value.
* For (*), `over_fits` inducts through the actual `Over` suffix. At each declaration the assigned newest variable is preserved and the type is reindexed by the preceding substitution. The `star` case applies the same substitution on both sides.
* For Figure 3, a valid valuation cannot satisfy an entailed contradiction. On a cover the left branch takes priority. The right computation rule uses the overlap premise when both faces hold.
* For Figure 4, `member` requires a section with domain ψ, membership in the fiber at every member of ψ, and the boundary equation at every member of φ. The section stores a function on all semantic members, including ones the ambient syntax cannot name. `section_beta` proves evaluation on that domain. Equality of sections uses function extensionality. The η case uses reconstruction of the section from its evaluations.

## A test of the boundary equations

In `Separation`, take the three-element model `Simplicial.chain 1` and the pointed set of booleans with distinguished value false. Form sections of the interval with the distinguished value prescribed on both endpoints. Compare a variable of this extension type with the constant section. `Separation.typed` verifies that both terms have supported typing derivations at the same type. A valid assignment takes the variable to the function that is false at the endpoints and true in the middle. The two values therefore differ. `Separation.not_constant` rules out a supported derivation of their judgmental equality. This example depends on the available unit rules and the restriction on proof trees.

## Limits

These results check both fragments at each valid assignment. There is no compatibility theorem with a Reedy interpretation, a universe of codes, or general change of the independent shape. Section values retain the syntactic domain tag. Figure 4 congruence uses the same inclusion on the two sides. Extending congruence to distinct presentations of equivalent shapes would require a different representation or a comparison theorem. Storing arbitrary functions from the entire value tree back into itself would violate strict positivity. [Typed functions and based J](identity.md) develops a separate interpretation of operations on the fibers of this model and explains which judgments it validates.
