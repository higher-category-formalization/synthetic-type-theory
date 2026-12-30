# A rigid diagonal in the generated equality of base maps

[Research goals](../../research-goals.md) · [Foundation](../../formalization/Foundation/) · [Lean proof](DiagonalBase.lean)

In the simplicial signature let

$$
  D=(x,y:\mathbb{I}\mid x\equiv y),
  \quad e=(x,y),\quad d=(x,x).
$$

The slots of $x,y$ are 0 and 1 respectively. Both tuples define
endomorphisms of $D$. In Lean, `BaseMap B U ρ` denotes a map from
$U$ to $B$. Raw substitution retains point constructors, including
projections applied to pairs.

| Lean declaration | Checked result |
| --- | --- |
| `identity`, `diagonal` | Both substitutions are typed and respect the diagonal face. |
| `component` | For each slot, $D$ entails equality of the two images. |
| `semantics`, `all_points`, `all_topes` | Every valuation satisfying the face gives identical pullbacks and evaluations in every Foundation point and tope interpretation. |
| `rigid`, `separated` | Every tuple related to the raw identity by `BaseEq` is literally that identity. In particular $e$ and $d$ have no such derivation. |
| `in_square`, `failure_of_cancellation` | After composition with the inclusion of $D$ into the unconstrained square, the two maps are related by `BaseEq`. Cancellation of this inclusion thus fails for that congruence. |

## Proof

`isolated` proves an invariant with arbitrary surrounding substitutions.
If a generated comparison is placed between maps so that the total
composite is an endomorphism of $D$, being the raw identity is invariant
under the comparison. This statement lifts the generator calculation to
the equivalence and composition rules by induction. Composition uses two
applications of the invariant, changing one factor at a time. Thus there
is no need to construct a list of all elementary moves.

For a generator, suppose one composite is the identity. Let $z$ be the
fresh variable changed by a single comparison. The two output points
before substitution must be variables. Every other point constructor
survives substitution, by `output`. If both variables are old, changing
$z$ preserves the tuple. If both are $z$, both raw outputs coincide,
contradicting the distinct syntax of $x,y$.

The remaining case uses $z$ exactly once. In `mix`, hold the older
substitution fixed and specialize the value of $z$ to its value at
$(0,0)$. This still gives a base map. For a shape comparison, membership
depends only on the fresh point. In particular it is available by
reindexing the original membership along the map constant at $(0,0)$.
Now evaluate at $(1,1)$ in the two-element chain. The resulting tuple
has one coordinate zero and the other one. Soundness of the diagonal
face of this mixed map gives a contradiction. The valuation theorem
`chain_models 0` is used only for this elementary step.

## Consequences for signatures

Replacing generated equality by componentwise entailment in an arity
that can include several points constrained by shared faces would enlarge
this specific congruence. A model may identify the two maps already.
Semantic agreement does not reflect the generated relation. The updated pilot also proves `square_types` for every
type formed on the square. In the language with one free type over D,
`Derivation.symbol_base` shows that every chain of judgmental
equalities between occurrences of that symbol gives a generated base
comparison. Consequently `unequal` rules out a type equality between the
two well-formed instances, even though every point component agrees.
This result uses the generated version of `symbolEq`. It does not settle
comparison of arbitrary types over D in the bare language. The proof uses the current shape syntax and
raw point substitution. Allowing a fresh shape to depend on the older
parameters, or quotienting raw points before substitution, would call
for another analysis.

## Reproduce

From this directory, run `lake build` and `lake env lean Checks.lean`.
The audit covers the declarations in `RSTT.Simplicial.DiagonalBase`,
including private declarations, and allows `propext` and `Quot.sound`.
