# Extension type pilot

Run from this directory with the pinned Lean toolchain.

```sh
lake build
lake env lean Checks.lean
```

The tested inductive families and their proofs now live in [Foundation](../../formalization/Foundation/Foundation/RSTT/Extension.lean).

[Trial.lean](Trial.lean) imports the integrated library and checks the public rule signatures. Its two independent calculations specialize the generic exchange equations to any argument x and member s. They give (forward f)(x)(s) ≡ f(s)(x) and (backward g)(s)(x) ≡ g(x)(s), both at Y(s,x). [Checks.lean](Checks.lean) prints the transitive axiom dependencies of these derivations and the core theorems.

## Questions and checks

- Can the two scopes vary independently? The fresh point acts on the family and boundary. An ordinary tuple is weakened in the point direction on entry. `Tm.mixed` and `Ty.mixed` prove the resulting substitution squares.
- Can (2.2) compare types under a point binder? `BaseMap.swapOver` moves the generic comparison point after the shape point. `Derivation.compareAlong` generalizes the induction over a map into that generic context. Recursive calls still use actual subderivations.
- Does (*) still suffice for simultaneous ordinary substitution into equality? The same prefix induction works after extending `prepend`. The test in [Tests.Extensions](../../formalization/Foundation/Tests/Extensions.lean) specializes a family containing f(u) under a second point t, then substitutes a shape function for f.
- Is boundary computation limited to introduction forms? Both ends of an interval are evaluated on a section variable. A triangular section over the inner horn computes on a variable bottom edge via the point projection law.
- Do the maps of [RS v5, Theorem 4.1](https://arxiv.org/pdf/1705.07442v5#page=19) respect the prescribed boundary? The reverse map needs ordinary Π-η on the small face. `Exchange.iso` checks both object terms and judgmental inverse laws. Its parameters are formation judgments, with no universe or function extensionality axiom.

The trial checks the public application rule with only section typing, point typing and membership. Internally `evalAt` stores a redundant formation premise for the proof of congruence. Regularity reconstructs this formation independently from section typing. The raw shape pair is fixed and its inclusion proof is carried by the judgment. No equality of mutually entailing shape presentations is assumed.
