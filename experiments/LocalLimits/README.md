# Restriction on homotopies and dependent sections

Work in the object calculus with j : A → B and a small T. Write
“local” for invertibility of restriction (B → T) → (A → T).
[Examples](Examples.lean) checks the public statements using
TT.restrictAt. The operations are closed terms available under
arbitrary additional parameters.

* [LimitPaths](../../formalization/FlatParameters/FlatParameters/LimitPaths.lean).
  When T is local and f,g : B → T, restriction of the homotopies
  f ~ g is an equivalence. For a fixed f, the total space of g
  and boundary homotopies is contractible by induction along
  restriction. The identity system theorem identifies the boundary
  family with paths, and J compares this identification with
  restriction of happly. Cancellation proves the claim.
* [LimitTotal](../../formalization/FlatParameters/FlatParameters/LimitTotal.lean).
  For P : T → U, suppose that T is local and the dependent
  sections of P ∘ f restrict by an equivalence for **every** f.
  Then Σ(T,P) is local. First extend over the specified base map.
  Transport to an arbitrary boundary using the path in the base
  restriction fiber. Its contraction compares the selected preimage
  with the canonical preimage. The two inverse laws also use
  propositional reconstruction of pairs of sections.
* [LimitPi](../../formalization/FlatParameters/FlatParameters/LimitPi.lean).
  For u : X → B → U, equivalence on restrictions for each u(x)
  gives equivalence for b ↦ Π x, u(x,b). The inverse transposes the
  sections and uses the inverse in each row.

## Evaluation

This extends the earlier constant-map tests to arbitrary j, including
the inner horn inclusion. The second result still takes as input
a family over T. A family varying separately over B calls for
a dependent version. Certificates separate the β calculation in the
chosen base fiber from the typing of its concatenation. All three
statements were also checked after importing the promoted files.
