import FlatParameters.MatchingAction

/-! Path evaluation at the common vertex. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)
def front (k : Form) (d : Frame) (h a f : Form) := square (standard d a f)
  (mark d a f) (lam (pointed d a f) id) (restrictFixed k d h a f) (restrictTags k d h a f)

def frontTerm := lam liftPathType fun see => lam transportType fun k =>
  lineParams lam fun d h a f => lam (standard d a f) fun z =>
    let t := fst z
    let x := eq (app (d.first t) d.b) (app f d.b)
    let pack := lam x fun r => pair (pointed d a f) (destination d t h) (moving k d h a f t r)
    two (six see d.i d.b a (d.first t) f (snd z)) (pointed d a f) pack
def frontType := all transportType fun k => lineParams all (front k)
def rawFront := all transportType fun k => lineParams all fun d h a f => all (standard d a f) fun z =>
  let t := fst z
  let x := eq (app (d.first t) d.b) (app f d.b)
  let pack := lam x fun r => pair (pointed d a f) (destination d t h) (moving k d h a f t r)
  let u := two (Relative.pointwise d.i a (d.first t) f) (snd z) d.b
  let v := ap (endpoint d a) (snd z)
  eq (app pack u) (app pack v)
theorem rawFrontChecked : Every .empty (frontTerm 0) (arr liftPathType rawFront 0) :=
  validate (by unfold accepts; decide +kernel)
theorem frontBeta : Conv (rawFront 0) (frontType 0) :=
  ((conversion _ _ 80).get (by decide +kernel)).down

end RSTT.FlatParameters.Derivation.Matching
