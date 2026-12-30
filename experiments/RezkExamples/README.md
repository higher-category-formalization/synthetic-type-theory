# Tests for the interpreted examples

Run `lake build` and `lake env lean Checks.lean` here. The pilot
checks the public applications using [FiniteApplications](../FiniteApplications/)
and [RezkGeometry](../RezkGeometry/) as separate dependencies.
The [library guide](../../formalization/RezkExamples/) records the
realizations, the two sizes of finite pointed sets, and the obstruction
to discreteness for the classifier.

The canonical Lean sources for RezkExamples now live in [formalization/RezkExamples](../../formalization/RezkExamples/). This experiment builds those same modules and retains its own checks.
