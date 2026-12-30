import FlatParameters.RhoOrdinaryPoints

/-! A pair of edge sections with its path over the specified base path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

namespace Context
theorem partTyped0 (Γ : Env) : Judges (pairContext Γ 0) (part I lo X A W P 7) (sectionsOver I lo X A W P 7) :=
  checkAfter (u:=part i b x a (free 4) (free 5) 6) (t:=sectionsOver i b x a (free 4) (free 5) 6) (inCode 0)
    (twoMore Γ 0) (by decide +kernel)
theorem partTyped1 (Γ : Env) : Judges (pairContext Γ 1) (part I lo X A W P 7) (sectionsOver I lo X A W P 7) :=
  checkAfter (u:=part i b x a (free 4) (free 5) 6) (t:=sectionsOver i b x a (free 4) (free 5) 6) (inCode 1)
    (twoMore Γ 1) (by decide +kernel)
end Context
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
