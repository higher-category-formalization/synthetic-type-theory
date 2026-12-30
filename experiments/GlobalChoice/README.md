# From pointwise promotion to an equivalence of selections

Let B index lines, S(u) edges above a line and A(u) their possible
starting values. The evaluation k(u) : S(u) → A(u) gives a request
fiber with an explicit path. Let r : C → B send a diagram to its
first line. Write P(u,f) for a local proposition and T(z,g) for a
proposition on diagrams with first edge g over r(z). Define

    G(u,f) = Π z:C, Π e:u=r(z), T(z, transport S e f)
    L(H)   = Π u:B, Π x:A(u), Σ f:S(u), (k(u,f)=x) × H(u,f).

The comparison proves L(P) ≃ L(G) given

* a diagram d(u) for each line and a path u = r(d(u)),
* T(d(u),g) → P(r(d(u)),g), and
* L(P) → Π z g, P(r(z),g) → T(z,g).

The last arrow may use the complete selection. The forward map
transports P along the arbitrary path e before applying promotion.
For the inverse, test on d(u) and pull back along the specified
path using J. On the return trips only the proof changes. Splitting
the dependent pairs leaves the edge and the original starting path
unchanged. This proof needs neither propositionhood of L(P) nor
a truncation of extension data.

B,C are in U₁, with S,A,P,T small. G is in U₁. The use of function
extensionality with small domain and large fibers is derived using
a contractible extra coordinate and typed η. The opposite direction
uses the earlier mixed extensionality theorem.

The pilot checked both composites and audited the transitive
dependencies before integration into [GlobalAssemble](../../formalization/FlatParameters/FlatParameters/GlobalAssemble.lean).
Run `lake env lean -j1 ../../experiments/GlobalChoice/Examples.lean`
in formalization/FlatParameters. Instantiation at the restriction
of triangle sections requires the repeated-line comparison and
promotion for this specific P and T.
