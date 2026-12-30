# Operations on spaces with distinguished points

[Library](../../formalization/ModalUniverses/ModalUniverses/Structured.lean) ·
[Client examples](Structures.lean) ·
Structure homomorphism principle

A unary operation on pointed spaces takes a point c of A and an
argument x of A to a point t(A,c,x) of A. A uniform operation of
this kind fixes c up to a path. Given a map k from A to B and a path
from k(c) to the chosen point d of B, we obtain a path

    t(B,d,k(x)) = k(t(A,c,x)).

The same result holds with a family of inputs indexed by any Lean
type ι and an independent parameter p. In this case there is a
path from k(xᵢ) to yᵢ for each index, and the conclusion compares
t(p,B,y) with k(t(p,A,x)). These are paths in the split identity
family over the whole parameter context. The map k may vary with
that context.

## Stage 1. What is a uniform operation?

The bisimplicial set `tuples ι` stores a code and one point in its
fiber for each index. `pack` assembles a family of sections of the
pointed display. `unpack` and `pack_unique` compute the two round
trips. A parametrized operation is a section of the pointed display
at the code projection on P × tuples ι. The substitution formula
`applyOp_pull` is strict. The code level is u+1 for presentations in
u. An index type in v gives tuple values in max (u+1) v.

**Review.** A function chosen separately at each external space
would give no evaluation on a varying code. The section supplies
this evaluation. Its definition asks only for membership in the
specified fiber. Commutation with maps k of decoded families is a
consequence. For ι = Bool, the two projections compute the constant
operation at c and the identity operation on x.

## Stage 2. How does a map act on all inputs at once?

`Pointed.realizing` gives a dependent line from xᵢ to k(xᵢ) for
each index over the same line classifying k. In `apply_along` these
lines form a tuple on the horizontal cylinder. Evaluating the operation
there keeps p fixed. The endpoint computations give the desired
values of the operation. Compare this line with the lift obtained by
realizing k at the original output. Their base and source agree, so
`Pointed.compare` gives a vertical homotopy over B. This proves
`Structured.natural`.

**Review.** Equality of the base line matters as much as equality of
the initial point. The comparison gives no strict equality of the
target maps. Specializing to the constant endomorphism at c proves
the diagonal law t(p,A,(c)ᵢ) = c. This extends the constant-map
argument for [Gratzer, Weinberger and Buchholtz, Lemma 7.2](https://arxiv.org/pdf/2407.09146v2#page=32)
without choosing a terminal code.

## Stage 3. How much preservation data does the caller supply?

`Structured.preserves` takes a split identity from k(xᵢ) to yᵢ at
each index. To evaluate the operation on all these paths, first use
`deformation_of_path` to obtain vertical lines with a common fixed
base. Return to the chosen split identity display using
`path_of_deformation`. The two paths now start at t(p,B,(k(xᵢ))ᵢ).
The motive of `changeFirst` varies that endpoint. Two-binder J yields
the required identity from t(p,B,y) to k(t(p,A,x)).

`Structured.application` accepts preservation proofs in
`Directed.Proves`. It uses `Reading.transfer` on each proof and
`Reading.output` on each named input. The separate comparison
`send_field` identifies the map on an arbitrary semantic argument
with the evaluated field of the original program. In the last
[example](Structures.lean), a family of raw unary programs supplies
the inputs. Comparing two lifts in the directed calculus discharges
all the preservation premises.

**Review.** The operation on tuples can be an arbitrary semantic
section. Its value need not have a name in the raw language. The
result concerns spaces with constants. It leaves the classification
of arrows for structures with multiplication and equations, such as
monoids, open. No claim of a chosen homotopy coherent in all choices
of k follows from the existence of a relative path for each given k.

## Verification

From [ModalUniverses](../../formalization/ModalUniverses/) run

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/ModalSTT/Structures.lean
```
