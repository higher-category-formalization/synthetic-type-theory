# Transport in a glued family

## 1. Pilot

Fix a vertical line and start at an arbitrary pair z in its initial
fiber. Project the chosen local edge to the constant family on F₁(x).
The projected values at the two ends agree by stationarity. The source
path gives the value at zero, and the fiber path in z identifies this
value with α(x) of the underlying point. Function extensionality gives
the commuting square on the whole initial fiber. Starting instead
at the pair with first coordinate α(x)(a) and constant witness
(a, refl) yields a second equality, now of functions on F₀(x).

## 2. Integration

The proof checks the restriction of both the chosen lifts and
preservation to the segment i ↦ (x,i). The constant target test is
`Stationary.constantTyped` applied using the Segal test inferred from
relative innerness and the pointwise Rezk test. The map `travel`
starts in the canonical coordinates at zero, takes the endpoint at
one of the lift along this segment, and projects its first component.
`corollary` passes the selected lifts of the four-test witness itself
to the comparison. The marked line rules and unary locality enter
through the construction of the projection in `projectionMorphism`.

The eleven pilot files passed before transfer. The build
`lake build FlatParameters.VerticalPoint` completed 1,539 jobs.

## 3. Client and audit

`Examples.lean` specializes the second equality at a free point of
an open base. Its right-hand side is exactly the application of the
original family map. `Checks.lean` audited 12,074 declarations for
the standard three Lean axioms and verified three proof dependency
checks.
