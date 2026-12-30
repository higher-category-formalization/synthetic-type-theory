# Tagged split families

The package retains the syntactic head of a type while using its
original Reedy display for all geometric operations. Its only library
dependency is `ReedyModel`. The first import is
[ReedyModel.LocalUniverses](../ReedyModel/ReedyModel/LocalUniverses.lean).
There is no dependency on an evaluator or on a particular signature.

## Interface

Import `TaggedFamilies`. All names are relative to
`RSTT.Simplicial.Split.Tagged`.

* [Basic](TaggedFamilies/Basic.lean) defines `Tag.{u}` and
  `Tag.display`. A leaf stores a natural-number declaration slot and
  **any** `Display admissible.{u}`. Slots are identifiers in the
  surrounding signature. No distinctness of the assigned displays is
  assumed. The extension tag retains both shapes and mere inhabitation
  of the inclusion judgment. The choice of an inclusion proof does
  not affect the underlying geometric map.
* `Ty X` contains a tag and a name into the parameter object of its
  display. `Elem X` contains a tag and a map into its total object.
  `T.forget` and `a.forget` return the original split family and
  element. `T.Value` unfolds to the same section type as
  `T.forget.Value`. Thus existing operations such as `Split.lam` and
  `Split.applyAt` operate on these sections directly.
* [Operations](TaggedFamilies/Operations.lean) defines the type formers
  and their reindexing equations. For instance
  `(A.pi P).forget = A.forget.pi P.forget` holds by reflexivity.
* [Inversion](TaggedFamilies/Inversion.lean) derives `Ty.pi_inj`,
  `Ty.sigma_inj`, `Ty.identity_inj`, `Ty.extension_inj` and
  `Ty.leaf_inj`. Dependent arguments are compared by heterogeneous
  equality. After identifying the first argument, use `eq_of_heq`.
  The extension lemma works for two arbitrary proofs of the same
  inclusion. The shape indices themselves are recorded in the tag.
* [Comprehension](TaggedFamilies/Comprehension.lean) gives the tagged
  category with families `cwf`. Contexts, substitutions and chosen
  pullbacks agree with the original model. `readValue` and `value`
  relate ordinary sections to the fiber of the tagged term presheaf.
  `forget_pair` compares comprehension pairing in both presentations.

## Scope

Equality of two tagged Π names determines their domains by projection.
Once the domains agree, `decode_encode` recovers the codomains over
the same comprehension. The Σ case uses the identical naming map.
For identity types the two endpoint maps recover the sections and hence
their common base. Extension names retain both the curried family and
the curried boundary, so uncurrying recovers each.

These arguments assume equality of tagged families. They provide no
injectivity principle on arbitrary underlying displays. An external
slot can even carry the exact display of an ordinary product, and two
slots can carry the same display. A proof of determinacy must still
handle hidden intermediate types in elimination spines and prove that
the typing and equality judgments produce matching observations. No
subsingleton assumption on sections occurs here.

## Verification

```sh
lake build
lake env lean Checks.lean
```
