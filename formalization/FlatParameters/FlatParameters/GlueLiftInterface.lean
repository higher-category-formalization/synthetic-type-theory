import FlatParameters.RelativeGlueSquare

/-! Descend a value specified at k(0) = 0 to a value specified at
k(i) = 0. The output includes its comparison with every original
value. Only the upper unary test on a clipped line is used. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction Horn
open GluingHorn (op symmetric set twoBounds chosen recoverType boundType simple meet)
set_option maxRecDepth 24000
set_option maxHeartbeats 4100000

def agrees (z w d u : Form) := Form.sum (arr w d) fun v =>
  all w fun x => all z fun y => eq (app v x) (app u y)
def access (i b q s : Form) := all i fun j => all (U 0) fun d =>
  arr (app s d) (all (arr (app q b) d) (agrees (app q b) (app q j) d))
def zeros (i b k : Form) := lam i fun j => eq (app k j) b

end RSTT.FlatParameters.Derivation.GlueLift
