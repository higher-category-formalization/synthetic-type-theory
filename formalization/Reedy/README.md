# Reedy semantics

Run `lake build` and `lake env lean Checks.lean` here. This package
depends on [Diagrams](../Diagrams) and uses the lean-formalizations and
Mathlib revisions selected by the HTT build recorded in [ReedyModel](../ReedyModel).
The three downstream packages share an ignored checkout directory
at the repository root. Run Lake from within the selected package.

Import `Reedy` and open `RSTT.Simplicial.Transfer.Reedy`. See the
[experiment reviews](../../experiments/Reedy/README.md) for proof scope
and the additional assumptions of the universe experiments. The
presheaf library and Foundation remain independent of Mathlib.

| Entry point | Result |
| --- | --- |
| `fibration`, `rectangleTest`, `matching` | Compare the lifting classes on diagram maps with HCFP. The two boundary tests detect trivial fibrations. |
| `displayIso`, `extension`, `shape_trivial`, `extension_trivial` | Identify the Leibniz corner and prove closure under shape extensions, including the trivial case with a prescribed boundary. |
| `changeName`, `changeTerm`, `boundaryValue` | Compute reindexing and evaluation after the diagram comparison. |
| `native_a21`, `shape_a21` | Characterize Segal spaces using the Mathlib horn or the Foundation shape. |
| `left_iff`, `a27`, `a29_test` | Test left fibrations using the endpoint corner, initial face display or (A.29). |

The comparison works at an arbitrary common ambient Lean level. The
building blocks for the shapes have level zero. No global model category
instance or strict inverse of a restriction map is required.

See [ReedyModel](../ReedyModel/) for the homotopy pullback criterion.
