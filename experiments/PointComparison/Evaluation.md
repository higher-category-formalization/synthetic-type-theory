# Application congruence and general point comparison

For the pinned fragments before and after J, the following three presentations derive
the same judgments.

- **C** adds the general shape-relative `pointOn` rule to A.
- **A + E** adds comparison of two evaluations of an empty-boundary
  shape function. The function can be any well-typed term.
- **A + Eᵥ** restricts the function in E to an ordinary variable.

Here A is the [displayed baseline](README.md) with the whole-cube (2.2),
ordinary Π and primitive (*). It remains open whether A alone derives
general `pointOn`. The [diagonal experiment](Diagonal.md) reduces that
question to one variable in A. The comparison below gives an alternative
*presentation* of C and supplies no semantic soundness theorem.
Foundation continues to use C.

## The input rule E

Let B stand for Ξ ∣ Φ. Take a shape D = {x : I ∣ ψ(x)} and an ordinary
context Γ over B. Suppose

- Γ ⊢ f : Π(x : D) F(x), written `Ty.shapePi ψ F`. Its boundary is empty.
- s and t have cube I. In Φ we can derive ψ(s), ψ(t) and s ≡ t.
- Γ ⊢ F(s) ≡ F(t) type.

Then E infers Γ ⊢ f(s) ≡ f(t) : F(s). The point comparison is a tope
sequent. The last premise and the conclusion are judgmental equalities.
F can depend on x, and Γ is fixed when E is applied. Eᵥ changes only the
function position to a de Bruijn variable. See
[`evaluation.py`](evaluation.py) for the constructors and all new
cases of base change, left weakening and regularity.

The independent structural proofs matter. Reindexing the tope data
uses the same base map as the two fibers. Left weakening sends every
variable to a variable. Simultaneous ordinary substitution into *an
existing equality* follows from left weakening and (*) through an
arbitrary suffix, so it requires no constructor-by-constructor replay
of Eᵥ at a substituted non-variable. Regularity obtains both fibers from
the type comparison, uses `evalAt` twice, and converts the right result.
Context conversion uses the typed identity assignment as in A. None of
these steps uses a derived shape comparison.

## From E to C

[The proof](PointComparison/Evaluation.lean) builds derivation trees.
Let Γ(x) ⊢ a(x) : F(x) over B,x : D, allowing any dependence of Γ on x.
The target judgment in Γ(s) compares a(s) with a(t) at F(s). Write H₁
for `CtxEq` between Γ(s) and Γ(t), and H₂ for the comparison of F(s)
and F(t) in Γ(s).

1. **`Comparison.conditional`** takes H₁ and H₂ and recurses on the
   ordinary telescope. In the empty context it abstracts a over D,
   applies E, and computes on both sides by extension β. At a final
   declaration y : P(x), H₁ supplies the shorter comparison, both
   domain formations and a comparison of P(s) and P(t). Construct a
   comparison of Π types with `piEq` using H₂ for the codomain in the
   left extended context. Recurse on λy.a in the shorter context,
   weaken the equation and apply both functions to the newest variable
   (`expandEq`). Two ordinary β equations (`expandLam`) finish the
   proof. Move the right equation to the left context before converting
   its type using H₂. No Π injectivity is used. The result type may
   grow during this induction.
2. **`Comparison.formation`** takes H₁ and produces H₂ by recursion on
   the formation tree. Unit uses reflexivity. Paths first compare the
   carrier, then use stage 1 on both endpoints. For Π and Σ extend H₁
   with the domain comparison before descending into the codomain.
   For an extension, swap the two independent point binders and their
   shape hypotheses. Compare the family under the larger shape, then
   restrict that comparison along the inclusion to use stage 1 on the
   prescribed boundary. Varying a base map keeps the recursive call
   on the original formation subderivation. `BaseMap.swapShapes` here
   repeats the elementary exchange argument from the pinned point
   binder proof, using only the cube and tope layer.
3. **`Comparison.telescope`** builds H₁ in order from the empty prefix
   by applying stage 2 to each declaration. Finally `admissible` uses
   regularity for Γ and F, then stages 3, 2 and 1. Its only inputs
   are the point typings, both memberships, local equality and the
   generic term typing. In particular no fiber comparison, comparison
   of contexts, global equation of points or globally typed extension
   of a is assumed.

The [variable proof](PointComparison/Variables.lean) recovers E from
Eᵥ. Extend Γ by z : Π(x : D) F(x), weaken the fiber equality, apply Eᵥ
to z and use (*) with empty suffix to substitute f for z on both sides.
This only needs the newest variable. The formal primitive permits any
variable and the structural proofs cover all of them.

## From C to E

[`compareApplication`](PointComparison/Converse.lean) opens f at the
generic point of D and uses `pointOn` there. The ordinary context and f
are pulled back from B, so both point specializations cancel their
weakenings. This works for arbitrary boundaries. The explicit fiber
comparison can be ignored in C. `evalPoint` specializes to exactly E.

## What is checked

The source trees are fixed in [`prepare.py`](prepare.py). A uses
`cb2ea56`, C uses `b2d7e0c` and the shared cube and tope layer uses
`b2d7e0c`. The derivation rules of C are unchanged at `b07eda4`.
The generator checks that the syntax and suffix files match and that
removing the C rule recovers the A judgment file byte for byte after
newline normalization. All generated inputs are independent of the live
Foundation checkout.

The `--with-j` run replaces the eight ordinary core files changed by
annotated J with the corresponding files at `b2029b9`. To build A it
removes only the shape-relative constructor and the three branches
handling it in base change, left weakening and regularity. Applying this
removal to the pre-J files must recover the old A files exactly.
A retains its own point binder and context conversion proofs. The J
rules and both telescope binders are present in the two extended
systems and in all replay sources. The generator excludes downstream
uses of C from the extended cores.

The type grammar has unit, identity types, Π, Σ and extension types.
New type constructors require revisiting stage 2. J only adds a term
constructor, so the proof in `Evaluation.lean` is shared across runs.
Structural closure, regularity and replay are checked afresh.

Run the [reproduction commands](README.md) including the isolation check.
`ChecksEvaluation.lean` imports the two versions of the forward proof
without the C judgment or replay sources. `Checks.lean` compares the
constructor lists with A and checks the transitive Lean axioms, allowing
only `propext` and `Quot.sound`. With the diagonal reduction added,
the annotated J audit covered 13,699 RSTT declarations. It confirmed
that all five systems and four replay sources contain `idElim`,
`jBeta` and `jEq`.

The generated `Replay.lean` also translates **entire derivation trees**,
including occurrences inside arbitrary other rules. Each source inductive
is reproduced over the target's copy of the same syntax, base, judgments
and suffix relation. The generated Lean functions recurse on the source,
retain the exact judgment index, copy all shared constructors and use a
proved rule for the differing constructor.

| Source | Target | Lean function under RSTT |
| --- | --- | --- |
| C | A + E | `Evaluation.FromC.replay` |
| A + E | C | `Ordinary.FromE.replay` |
| A + E | A + Eᵥ | `Variable.FromE.replay` |
| A + Eᵥ | A + E | `Evaluation.FromVar.replay` |

This is mutual derivability in the specified fragment. It says nothing
about proof-tree identity, algorithmic conversion, preservation of a
particular model interpretation, or necessity of (*) or Π for every
possible proof. A checker can use E as a local interface provided it
also supplies the two membership proofs, local equality and fiber
conversion. Whether a particular Rzk implementation produces suitable
evidence remains a separate translation question.
