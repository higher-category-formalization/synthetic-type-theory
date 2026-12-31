import FlatParameters.AdjustedTransportApplied
import FlatParameters.AdjustedTransportComparison

/-! The commutativity condition on the actual double gluing follows from
square transport, including the paths normalizing the segment endpoints. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport

theorem component : TriangleAssembly.ComponentRule :=
  Normal.applyTo Normal.comparison

end RSTT.FlatParameters.Derivation.AdjustedTransport
