# Families over a varying space code

For a Reedy fibrant simplicial space X in universe `u+1`, use
`RSTT.Simplicial.SpaceFamilies`. A code belongs to the existing classifier
of left fibrations with small presentations in universe `u`.
No assumption that X is Segal or complete enters this argument.

## 1. Which families are classified?

[Coding](SpaceFamilies/Coding.lean) fixes an ordinary universe name.
`factor_syntax` identifies factorization through the space classifier with
inhabitation of the interpreted open RS §8 covariance predicate on the
decoded family. `include_cancel` proves uniqueness of the refined name.
This statement uses equality of the given names. Choosing names for
external objects up to equivalence is a separate problem.

`factor_probe` treats a parameter T by testing the entire decoded
projection over T × X. A general horizontal parameter may contribute
arrows of its own. The theorem therefore tests covariance in both factors.
One must distinguish this from testing only the X direction.

[Witness](SpaceFamilies/Witness.lean) forms the split type over
M = Spaces^X. For b in M, take each line in X and each point over the
first vertex of the line of codes obtained by applying b. The corresponding
type of lifts uses the low-face extension of RS. The witness supplies a
center and contracting paths for each of these types. The display of
lifts is a pullback of the universal left-fibration test. Closure of
trivial displays under contraction and dependent product gives
`witness_trivial`. In particular the result retains existing proof data on
a subobject, as expressed by `witness_extend`.

[Vertical](SpaceFamilies/Vertical.lean) identifies M with the native
internal hom by the actual evaluation map. `classifier_trivial` proves
that the resulting map

    W h → verticalMappingObject (obj X) (obj Spaces)

is a trivial Kan fibration. `relative` lifts every simplicial map K into
this mapping space while extending a specified witness on a simplicial
subset L of K. K can be a simplex and L its boundary, with no Kan
hypothesis. This gives the classification of *witnessed* space codes
over varying parameters. It does not build a right adjoint to interval
exponentiation in simplicial spaces.

## 2. Transport and change of parameter

[Centers](SpaceFamilies/Centers.lean) evaluates the Π in a supplied
witness, then reads the center of the resulting contraction.
`Center.raw_lies` proves the two lifting conditions on the original RS
low face. `Center.input_eq` identifies the full input to (A.29) after
changing the line and its first vertex to the geometric presentation.
`Center.value` is the actual point of the target fiber.
`Center.arrow_pull` and `Center.value_pull` preserve the chosen lift and
its endpoint on the nose for every change of parameter.

`Center.vertical` compares the lift with the uniform geometric choice
used for directed univalence. `Center.typed` connects it by a vertical
path to a lift whose endpoint evaluates the open RS §8 term of
[GrothSyntax](../GrothSyntax/). Both paths are relative to the input
arrow and initial point. There is no assertion that the two choices of
transport give equal simplicial maps.

For any K and s from K to W, `Probe.code` and `Probe.proof` recover
the name and proof supplied by s. The three restriction laws preserve
these data. `Probe.family` computes the HCFP uncurrying of the
projected map by evaluating this very code.

## 3. Ordinary names, category-valued families and interval power

[Coverage](SpaceFamilies/Coverage.lean) gives a criterion for extending
a boundary of witnesses over an ordinary universe name. `coverage`
proves that the lift exists exactly when the decoded family over the
whole product is a left fibration. The uniqueness of the refined name
gives the compatibility needed to apply the relative lifting theorem.

[CategoryTest](SpaceFamilies/CategoryTest.lean) applies the coherent
choice test of [Cocartesian](../Cocartesian/) on the zero row.
`CategoryTest.criterion` characterizes left fibrations among inner
fibrations by a uniform choice and Kan vertex fibers on the opposite.
`CategoryTest.coherent` also checks the strict fibers before taking
opposites for each decoded code family. `Center.begins`, `Center.over`
and `Center.ends` compute the prism of a supplied witness in the
generic family. `Center.marked` proves its cocartesian property.

[NotTiny](SpaceFamilies/NotTiny.lean) exhibits a vertically discrete
test for which interval exponentiation has no natural transpose
injective at the square. The test uses just simplicial presheaves.
The [cubical adjunction](../TinyInterval/) has a different domain.
The [experimental review](../../experiments/SpaceFamilies/README.md)
explains the two distinctions relevant to generalization.

`lake build` checks the library. `lake env lean -j1 Checks.lean` inspects
axiom dependencies, including generated and private declarations.
