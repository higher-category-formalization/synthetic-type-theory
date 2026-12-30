# A typed id and flat calculus

Import `ModalSTT.Syntax` and `ModalSTT.Structure` for the syntactic
calculus without geometry. Import `ModalSTT` to interpret it. In this
directory run `lake build` followed by `lake env lean Checks.lean`.

The syntax uses four sorts of judgments and an equality on presentations.
`c g` declares a context, `s g d f` a substitution from g to d,
`t g a` a type and `m g a x` a term. A modal theory is a set of premises.
`Raw.atom` names declarations, including families of arbitrary arity.
A family at d is applied by reindexing along an explicit substitution
into d. Variables use projections and the last variable. The annotated
variable has its type in the locked context. Equations are closed under
syntactic congruence and conversion. Reflexivity on untyped trees has
no typing consequence by itself. For model-theoretic use a signature must
have an interpretation satisfying **all** its premises.

`Derives.instantiate` gives simultaneous signature substitution.
`Derives.cut` and `Derives.weaken` act on theories. The internal
substitution operations have separate typed computation rules.
`World.sound` interprets an arbitrary derivation in an environment at any
Lean universe. It is relative to a model of the signature. The algebra of
values includes indices, so even an equality premise must respect those
indices. `Graph.unique` makes evaluation independent of typing derivations.
The default value outside the graph supplies no formation rule.

This is a contextual explicit-substitution fragment. It has no implicit
conversion oracle, no type checker and no assumption that the fragment
exhausts modal simplicial type theory. See the
[design reviews](../../experiments/ModalSTT/README.md).

## Elimination and interpretation

`Operations` supplies the resolved and annotated extensions, based J,
ordinary type operations and modal dependent products. A contextual
eliminator produces a term in the whole target context. Use a typed
substitution to specialize it to the desired argument. For paths this is
`endPath`, and for an ordinary extension it is `graph`.

`Extract` derives the counit and its computation from the rules.
`World.eval_extract`, `actual_beta`, and `actual_core` first identify the
evaluation, then compute it on introduction, then compare with the
HCFP core. `World.restrict` transports environments contravariantly
along interpretations of signatures.

`Derives.regular` proves the presuppositions of formation, typing and
substitution when the premise theory is regular. `Stability` proves
change of context for the two semantic eliminators and the counit,
including the transport along the equality of locked names.
[ModalUniverses](../ModalUniverses/) checks regularity of the declarations
used in the polymorphic identity example.

[TwoBinders](ModalSTT/TwoBinders.lean) compares the based context with
the telescope Γ, y : A, p : Id(x,y). The map from the telescope is
derivable. For the inverse the syntax uses a fresh substitution slot and
two explicit equations. Every resolved-world interpretation extends while preserving
evaluation after renaming. The comparison commutes with change of base,
and the resulting J computes the existing split eliminator. The
[example](../../experiments/BasedContext/Examples.lean) uses a motive
that mentions p.

[TwoBindersObstruction](ModalSTT/TwoBindersObstruction.lean) proves that
the closed instance with empty context, unit type and its point admits no
such inverse in the original empty theory. The [invariant](ModalSTT/NoInverse.lean)
records one bit of a based context. The center and the last shift in
`combine` erase this bit, and identity preserves it. All rules of
`Syntax` respect the invariant. Consequently even the first inverse
equation fails for every candidate raw expression. This separates the
specified resolved-world interpretation from derivability in this syntax.
It does not rule out other presentations of path induction.
