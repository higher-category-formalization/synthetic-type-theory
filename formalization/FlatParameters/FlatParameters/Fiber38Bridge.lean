import FlatParameters.Fiber38Generic

/-! Expose the map on paths as an application of the closed
operator. This permits instantiation without unfolding its transports. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def wrapped (i l r t d m a b : Form) := two (six rawMap i l r t d m) a b
def publicRule := params all fun i l r t d m =>
  arr (emb t (U 0) d) (arr (uniqueRecords i l r t d m)
    (all t fun a => all t fun b =>
      emb (paths i l r t a b) (maps d a b) (wrapped i l r t d m a b)))
def bridge := lam rule id
theorem bridgeChecked : Every .empty (bridge 0) (arr rule publicRule 0) :=
  validate (by unfold accepts; decide +kernel)
def publicOp := Expr.two .app (bridge 0) op
theorem publicTyped : Every .empty publicOp (publicRule 0) := bridgeChecked.app typed
end RSTT.FlatParameters.Derivation.Fiber38
