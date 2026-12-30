# Restriction with a fixed bottom edge

## 1. Pilot

For a family D on T, a section s and a predicate Q, mark a value y at
x by a map Q(x) → (y = s(x)). These marks are precisely the bottom
boundary data. A condition supported on Q extends uniquely from any
larger propositional face H. Relative sum closure therefore transfers
H-orthogonality from D to its family of marked values.

Use H = R ∨ Q. On H the marked values are R-local. On the R branch
evaluation gives a quasi-inverse. On the Q branch the marked type is
contractible by path induction and function extensionality. Elimination
from the truncated union uses the proof that invertibility is a
proposition. This gives an inverse to restriction from H to R with
both homotopies checked.

## 2. Integration

For the triangle, R is the equality of the first coordinate to one
and Q is the equality of the second to zero. Evaluation on the
standard right edge is an equivalence on sections of R. The proof
transports along equality of points and cancels the path chosen at
the canonical point before applying the transport. This accounts
for the witness of the order constraint. The final conversion uses
the concrete horn inclusion and right edge.

The thirteen modules passed as pilots before integration. Running
`lake build FlatParameters.EdgeInner` completed 1,373 jobs.

## 3. Client and audit

`Examples.lean` fixes the zero section of the constant interval family
and verifies the implication between the two restriction tests.
`Checks.lean` audited 11,253 declarations against the three standard
Lean axioms and verified three proof dependency tests.
