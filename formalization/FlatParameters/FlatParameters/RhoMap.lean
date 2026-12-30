import FlatParameters.RhoAligned

/-! Specialization of the operation on both sections, preserving its original de Bruijn variables. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

namespace Variables
theorem mapTyped0 (Γ : Env) : Judges (stage Γ 0) (correspondence 0 5) (oldToNew frame Triangular.compareTerm X A 5) :=
  useAt (u:=d.matchAt k j x a 10) (t:=oldToNew d k x a 10) Γ 0 (turnReady0.closed 0 _) (by decide +kernel)

theorem mapTyped1 (Γ : Env) : Judges (stage Γ 1) (correspondence 1 5) (oldToNew frame Triangular.compareTerm X A 5) :=
  useAt (u:=d.matchAt k j x a 10) (t:=oldToNew d k x a 10) Γ 1 (turnReady1.closed 0 _) (by decide +kernel)
end Variables
end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
