import FlatParameters.ShortEdgesCone

/-! Apply the common-vertex law after changing the
overlap to its value at the two reflexivity proofs. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def transport :=
  lam (U 0) fun a => lam a fun z => lam a fun x => lam a fun y =>
  lam (eq z y) fun l => lam (eq z x) fun r =>
  lam (eq y x) fun v => lam (eq y x) fun w => lam (eq v w) fun p =>
    let q := lam (eq y x) fun s => Seam.square a z y x l r s
    lam (app q v) fun t => carry 0 (eq y x) q v t w p
def transportType :=
  all (U 0) fun a => all a fun z => all a fun x => all a fun y =>
  all (eq z y) fun l => all (eq z x) fun r =>
  all (eq y x) fun v => all (eq y x) fun w =>
  arr (eq v w) (arr (Seam.square a z y x l r v) (Seam.square a z y x l r w))
theorem transportReady : Every .empty (transport 0) (transportType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.ShortEdges
