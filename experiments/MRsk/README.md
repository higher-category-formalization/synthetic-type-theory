# mRsk identity pilot

The [three excerpts and core checks](../../formalization/MRsk/README.md)
test the identity arrow from source text through certificate replay.

## Review 1 — the independent judgment

With both variables available, only the ordered de Bruijn indices (1, 0)
pass. The other three assignments would give the same type after diagonal
substitution. This is why the checker constructs the two-variable hom and
its two endpoint computations first. The left guard is transported by
tope symmetry. The two faces constrain the boundary only.

The test with a free loop shows that the endpoints do not determine the
source term. We kept the actual body and its computation at every typed
point in the certificate. The test with an independent target y isolates
the extra equality needed for a constant section. Neither test assumes a
general procedure for deciding judgmental equality.

## Review 2 — input and trust

The 291-byte fixture, a second alpha-renamed triple and the reversed
endpoint control reduce in Lean. Replay is equivalent to a declarative
specification and the accepted artifact is unique. The runtime suite rejects
24 mutations, a forged candidate and a stale copy after a comment edit.
Fresh generation accepts the comment edit. No digest, native decision
procedure, solver or Rzk process is trusted to prove the fixture.

The prototype originally reduced strings directly. Character lists
made kernel reduction practical, with a proved UTF-8 round trip and
byte-for-byte replay. The five modules were verified in separate
`leanchecker` processes after an aggregate replay crashed. The core audit
checks all local declarations and 17 proof dependencies. These results
justify moving this profile to a Foundation-only package. Expanding the
scope to full Markdown files, imports, universes or arbitrary inferred
terms would require new source correspondence proofs.

## Review 3 — semantic interpretation and transfer

The transfer experiment is now in
[MRskTransfer](../../formalization/MRskTransfer/README.md).

The section under an arbitrary generalized point comes from open
soundness for the actual verified term. Typing alone constructs its two
endpoints. Only the comparison with the constant line needs the checked
judgmental equality. Restriction to the bidegree (0,0) test, the
fixed-source fiber comparison and a change of presentation produce the
ordinary HCFP equality. No additional object-theoretic assumption or
Segal hypothesis was needed.

The audit checks the construction and its comparison separately, with
16 required dependencies each. It also scans the transitive axioms of
all 536 declarations in the two packages. The only allowed Lean axioms
are `propext`, `Classical.choice` and `Quot.sound`.

This directory is now a separate Lake consumer. Run these checks here.

```sh
lake --wfail build
lake env leanchecker --verbose MRskConsumer
```

[MRskConsumer.lean](MRskConsumer.lean) imports the public package
and uses both the native identity comparison and its postcomposition by
an arbitrary map, without supplying any syntax or model data.
