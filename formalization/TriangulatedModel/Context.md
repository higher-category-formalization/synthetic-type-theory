# Split comprehension and local universes

Use `import TriangulatedModel.CodeTerms` and
`open RSTT.Triangulated.Context`. The underlying category with families
is `model`. It instantiates the existing
[Foundation interface](../Foundation/Foundation/Semantics/Comprehension.lean)
directly on cubical spaces.

## Reading a family

A `Display` consists of an injective fibration `p : E ⟶ V` and its two
objects. A `Family Γ` pairs a display with its name `Γ ⟶ V`.
The comprehension `A.total` is the pullback of `A.d.p` along `A.name`.
Its two projections are `A.projection` and `A.coord`. The former is
again an injective fibration. A value is a lift of the name to the
total object of the display. The equivalences `values` and `sections`
identify these lifts with typed terms and sections respectively.

[Substitution](TriangulatedModel/Substitution.lean) proves the
coordinate equations of the lifted substitution. Its `graph_lift`
identifies substitution into the newest variable before and after
a context change. For a whole dependent suffix, `telescope_square`
turns the Cartesian property from Foundation into an ordinary
pullback of cubical spaces. `telescope_fibration` and
`telescope_fibrant` check the projections and the context formed
from a fibrant starting context.

## Dependent types

* [Parameters](TriangulatedModel/Parameters.lean) uses a dependent
  product to classify the pair of a type A and a type C depending
  on a variable of type A. The same expression `A.encode C` names
  the parameters for both the sum and the product. Uniqueness of
  transposition gives `encode_pull`. The names and families satisfy
  equations under substitution.
* [Functions](TriangulatedModel/Functions.lean) constructs `lam`
  and `body` by transposition and application at the newest variable.
  `beta` and `eta` identify the two composites. `app` substitutes a
  given argument into the body. [Pairs](TriangulatedModel/Pairs.lean)
  proves both projections of a pair and the reconstruction equation.
  The second projection is typed over the first. When the names are
  propositionally equal, the projection law compares the underlying
  maps in the shared display.
* [Elimination](TriangulatedModel/Elimination.lean) solves a universal
  square. The first parameter space classifies motives. The next
  one classifies a branch for each motive. The acyclic mono in this
  square remains acyclic after these two base changes.
  [ElimTerm](TriangulatedModel/ElimTerm.lean) instantiates this
  solution. [ElimStability](TriangulatedModel/ElimStability.lean)
  proves that the choice commutes with substitution.
* [PathTerms](TriangulatedModel/PathTerms.lean) uses this eliminator
  for the reflexivity section of the vertical path family.
  [PathContext](TriangulatedModel/PathContext.lean) compares that
  family with the actual telescope of two variables of a common
  type and a proof of their equality. `induction_beta` computes on
  the diagonal. `induction_pull` computes after arbitrary change
  of context using the induced Cartesian square `pathLift_square`.

## Universe levels

Over `Cubes.{u+1}`, a term of `universeType Γ` names a display
with fibers in universe u. `decode_pull` holds definitionally.
For an arbitrary bounded local display, `Family.classify` chooses
the name on the parameter object before substitution. The comparison
with decoding is the natural isomorphism `Family.comparison`.
[CodeTerms](TriangulatedModel/CodeTerms.lean) provides
`Code.pi`, `Code.sigma` and `Code.identity` as actual terms of
the same universe, with substitution equations and equivalences
on decoded values.

The ambient category admits arbitrary parameter objects and contexts.
The fibrancy and size results state their hypotheses independently.
## Based path induction

For a point `a : A.Value`, `A.dependent a` is the identity type of the
weakened point and the new variable over `A.total`. Its total space has
the two binders of `LICS.Ctx.paths`. `basedIso` compares that telescope
with the fiber of the path source. The constant path is an acyclic
inclusion, so the same universal lifting construction yields
`Family.basedJ`. `Family.ind_beta` and `Family.ind_pull` compute the
specialized eliminator at reflexivity and after substitution. The
change of the two binders is cartesian by `Family.basedLift_top`.

## Annotated contexts

`ModeAction` uses `LICSModes.Mode`. A lock is the left adjoint to the
action on displays. The flat lock is the constant diagram on a colimit,
the sharp lock takes the constant diagram on points and the opposite
lock reverses the shape maps. `key` is the mate of a mode comparison.
`ModeRigidity` tests representables at their vertices to show uniqueness
of all comparisons between comparable normal forms. `ModeCoherence`
proves the unit, associativity, vertical and horizontal laws. Composite
locks are identified by specified isomorphisms.

`Locked.total μ A` extends Γ for `A : Family ((lock μ).obj Γ)`. The
extension uses the underlying rowwise fibration. `pair_newest` and
`eta` express its universal property. An inequality `Cell μ ν`
admits lookup under a ν-lock. Both pairing and arbitrary changes of
base commute with lookup by `access_pair` and `access_subst`.

## Modal binders and elimination

`RowProducts` proves preservation of injective fibrations by relative
exponentiation with a rowwise fibrant argument. This permits the
unreplaced annotated context as the domain of `Locked.pi`. The rules
`app_beta`, `pi_eta`, `pi_subst`, `lam_subst` and `app_subst` hold as
equalities. `boxAt` and `introAt` use any fixed injective replacement
of the display over its parameters.

`Locked.branch_pair` computes the change of context for elimination as
pairing the projection with `introAt` of the composite variable. The
second argument of `letMod` specifies the inner mode. Its motive is over
the outer annotated extension by the boxed type. `eliminate_beta` holds
over the composite extension. `letMod_beta` evaluates the same law at
an introduced term. `letMod_subst` follows by solving one universal
lifting problem over an object of parameters for motives and branches.
The proof works for any two of the four modes and arbitrary base changes.

## LICS syntax

`Scope Γ X` assigns each variable of a raw `LICS.Ctx` an element in
every suffix admitted by `Γ.use`. `Scope.post` describes the action of
keys. `Scope.Renames` checks agreement of every such reading across a
renaming. Weakening, locking, composition, keys and lifting a renaming
to an annotated extension preserve that agreement.

`Scope.Elab` relates raw statements and model data. Its constructors
interpret context formation, variables, unit, sums, identity types,
based induction, modal functions, boxes,
let-mod and generated substitutions. `Elab.action` computes the raw and
semantic images of a variable under any elaborated substitution.
`Elab.lift`, `Elab.single` and `Elab.branch` are derived from the
structural constructors. `Elab.forget` returns the underlying syntax
judgment. `Elab.beta`, `Elab.eta` and `Elab.letBeta` return typed raw
equalities and elaborations of both endpoints to one element.
`Elab.double` is the interpreted double substitution. `Elab.indBeta`,
`Elab.fstBeta`, `Elab.sndBeta` and `Elab.pairEta` check the corresponding
ordinary dependent computations. The second projection uses conversion
along first projection beta, with the same semantic family on both sides.

The graph keeps track of the chosen factorization for each box.
It does not assert a unique elaboration or that every raw derivation
has an elaboration. The latter is a separate completeness question.
The full rule induction in the finite model is documented in
[LICSModes](../LICSModes/).

## Ordinary and flat-parameter syntax

`Scope.Frame` uses the lookup rules of `FlatParameters.Env`.
`Russell.Elab` relates its expressions to the same cubical contexts.
`Elab.forget` yields `FlatParameters.Valid` or `FlatParameters.Judges`.
The graph covers type variables at level zero, naming and decoding,
unit, dependent functions and their typed eta path, sums, split,
identity, based induction, and flat formation, introduction and
dependent elimination. Each small type includes a bound on its display.
The comparison of a display with its classified family uses the natural
isomorphism above. `Elab.induction` constructs the based eliminator
in the context of an arbitrary type variable and an element of it.

`Family.splitIso` identifies the telescope of a dependent sum with
the context extended by its packed value. `Family.splitAt_pull`
checks substitution and `Family.curriedSplit_beta` applies the
curried branch at the two entries of a pair. `Family.indTerm`
abstracts a universe-valued motive, branch, endpoint and path.
`Family.indTerm_beta` computes the last two arguments at reflexivity
over the context of the generic motive and branch.

These results cover a fragment of the rules. Completeness of the
elaboration graph, higher Russell levels and the tiny operator are
outside this construction.

## The path-to-equivalence function

`Ua.identityProof` equips the actual identity function of the generic
family with specified contractions of all its fibers. More generally,
`IsoFibers.proof` works for a map that becomes an isomorphism after the
given base change. The center uses the inverse and reflexivity.
`IsoFibers.split_tuple` and `IsoFibers.split_final` read the fiber
variable as an endpoint and a path. Based induction supplies the path
from the center, with the specified computation at reflexivity.

A second based induction in the universe gives `Ua.canonical`.
`Ua.compute` computes its application at reflexivity to the entire
identity datum. `Ua.action_weak` proves that application of the actual
lambda term induces a weak equivalence of comprehensions over any pair
of names. `Ua.ua` is a term in the dependent product of contractions of
the fibers of this comparison. Its witness type is a trivial fibration.
`Ua.pull_idToEquiv` and `Ua.pull_ua` verify substitution on both terms.

`Russell.Elab.pathMap` assigns this interpretation to the derived raw
expression from `FlatParameters.Canonical.typed`. The graph interprets
that expression as a whole. `Elab.pathBeta` records raw conversion
and the corresponding semantic computation. `Elab.openUa` applies the
univalence rule with two independent free type variables.

## The interval signature

`A2.meaning` pairs each `TT.Basic` symbol admitted by `A2.Ground` with a
family and a term, and `Russell.Elab.basic` includes the resulting source judgment.
`A2.emptyElim` works with an arbitrary target family. The term that
takes a universe-valued motive uses level zero. The interval and
empty type have small displays.

`SetPaths.mono` shows that a path into a set-valued presheaf is
determined by its starting point. Its proof uses the components
adjunction and the actual path object. Thus the identity type in
`A2.Le` has at most one section, and `A2.order` identifies existence
with the pointwise lattice inequality. `A2.apart` eliminates a path
from bottom to top into the empty family. The lattice laws, uniqueness
and setness are abstracted terms over the corresponding telescopes.

`Russell.Elab.binary` uses two applications in the graph.
`Elab.meet` and `Elab.join` compute their respective lattice operations.
`Elab.simplex` elaborates `TT.simplex 0` in any open frame, using two
dependent sums and the identity between the meet and its first operand.

## Sorting an open pair

`A2.ordered` characterizes the image of the comprehension of the
double sum in the square, on arbitrary test objects. The inclusion
is monic. `A2.ordering` is the curried sorting term.
Its application has upper coordinate join and lower coordinate meet.
`A2.retraction` witnesses the identity between an arbitrary triangle
and the result of sorting its two coordinates. In fact they have
equal classifying maps.

`A2.Raw.comparison` computes the two projections of the raw
`FlatParameters.Triangle.ordering` by conversion on arbitrary
expressions. `A2.reads_unique` proves that the normalized coordinates
interpret as a unique section, given elaborations of the arguments.
`A2.comparison` pairs the source typing of retraction with the
semantic computation and recovery of every section. The comparison
uses uniqueness of the order witnesses. It does not require a chosen
interpretation of every intermediate path expression in the raw
retraction proof.

## Two-simplices and the local boundary

`A2.simplexIso X` identifies the comprehension of the double sum with
`X ⊗ nerve (Fin 3)`. The two cuts of a rank are its two ordered
coordinates. `side_rank`, `other_rank` and `diag_rank` compute the
three inclusions as postcomposition with 01, 12 and 02.

For any family on the interval over `X`, the source of
`A2.Restriction.toBoundary` is a term of the three nested products
in `TT.dtriangle`. Its output is a term of the double dependent sum
of two sections and a path between their values at zero.
`Family.ap` acts on the path comparing the two order proofs at zero
by based induction. This gives the actual third coordinate. It
computes to reflexivity since the two proofs coincide.

`A2.Restriction.side_computation`, `diag_computation` and
`common_computation` record the raw conversions of the three
projections of `TT.toBoundary` at an open triangle and their
geometric computations.

`A2.Restriction.restriction A` is the term of the function type from
dependent triangles to boundaries. Its `beta` theorem computes every
application as `toBoundary A t`. The type, body and function all commute
with arbitrary changes of context. In particular `toBoundary_subst`
is equality of classifying maps for the whole dependent pair, including
its path. `restriction_pull` gives the same law before application.
The source conversions still concern the projections at an open
triangle. These results do not establish the local contractibility
test.

## Reproduce

Run these commands from this package directory.

```sh
lake build TriangulatedModel.CodeTerms TriangulatedModel.SortComparison TriangulatedModel.BoundaryComparison TriangulatedModel.RestrictionTerm
lake env lean -j1 ContextChecks.lean
lake env lean -j1 ../../experiments/TriangulatedModel/ContextExamples.lean
```

The [client](../../experiments/TriangulatedModel/ContextExamples.lean)
forms the identity function, a function duplicating its argument,
the family of reflexivity terms and a reindexed path eliminator. It
also constructs terms through all three dependent code operations.
`introFunction` checks a closed modal beta equation for every mode.
`letUnderOpposite` checks a flat introduction under reversal.
