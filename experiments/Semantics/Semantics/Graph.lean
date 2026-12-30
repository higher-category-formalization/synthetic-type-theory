import Semantics.Graph.Triangle
import Semantics.Graph.Segal
import Semantics.Graph.Examples
import Semantics.Graph.Limits

/-!
# Graph interpretation of the full ordinary layer

`RSTT.Semantics.Graph.sound` checks Foundation derivations. The small
observation variant realizes full ordinary dependent products
(`full_product`). `Triangle.equation` and `Happly.iso` apply the
interpretation to RS 3.6 and 4.8(i). `Segal.criterion` transfers RS 5.5
to restriction between diagram spaces in the small observation model.
-/
