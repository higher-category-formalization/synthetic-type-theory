import FlatParameters.LinePairLabel

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (atEach)
open GlueLift (atLines markMap)
open ProductLine (lineData)
def assembleRule (n : Nat) := kinds all fun i p r s l j =>
  all (squareType i) fun q => arr (construct i p r s l j) (arr (part n i r s l j q) (admissible n i p r s l j q))
def assemble (n : Nat) := kinds lam fun i p r s l j =>
  lam (squareType i) fun q => lam (construct i p r s l j) fun e => lam (part n i r s l j q) fun c =>
  RelativeGluing.graph n lam fun x a b f =>
  lam (oneSide i r l q x a) fun t => lam (oneSide i r l q x b) fun v =>
  lam (markMap i p x a b f) fun h => lam (arr i x) fun u =>
    let y := mapTo i a u
    let z := mapTo i b u
    let g := mapTo i f u
    six e y z g (four c x a t u) (four c x b v u) (app h u)

theorem assembleTyped0 : Every .empty (assemble 0 0) (assembleRule 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem assembleTyped1 : Every .empty (assemble 1 0) (assembleRule 1 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
