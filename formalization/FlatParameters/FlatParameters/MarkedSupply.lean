import FlatParameters.MarkedSelected

/-! Package a chosen glued edge with both its locality proof and the
locality proof for its projection. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow familyMap glueAt atEach)
open GlueLift (mapType whole pullBack marks decoration zeros)
set_option maxRecDepth 34000
set_option maxHeartbeats 8100000

def reports (i m f g h q : Form) :=
  lam (whole i f g h q) fun v => two m g (pullBack i v)
def markLift (i b m f g h q : Form) :=
  let a := glueAt i f g h q
  enhanced i b a (app m a) (reports i m f g h q)
def supplied (i b m s : Form) := lineData i b m s all fun f g h k _ _ _ =>
  markLift i b m f g h (zeros i b k)
def compatibleEdges (i b m s : Form) := all (arr i i) fun k =>
  let q := zeros i b k
  all (arrow i) fun f => all (arrow i) fun g => all (familyMap i f g) fun h =>
  all (whole i f g h q) fun v => arr (atEach i s f) (arr (atEach i s g)
    (arr (decoration i b f h (app m f) (app m g) q v) (two m (glueAt i f g h q) v)))
def baseVariables (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (mapType i) fun m => k (arr (U 0) (U 0)) (body i b m)
def supplyType := baseVariables all fun i b m s => arr (compatibleEdges i b m s) (supplied i b m s)
def supplyBody := baseVariables lam fun i b m s => lam (compatibleEdges i b m s) fun loc =>
  lineData i b m s lam fun f g h k sf sg e =>
    let q := zeros i b k
    let a := glueAt i f g h q
    let p := app m a
    let r := reports i m f g h q
    lam (GlueLift.glAt f g h q b) fun x =>
      let w := app e x
      let v := fst w
      let z := snd (snd w)
      let test := two (six loc k f g h v sf) sg z
      let d := marks i b a p x
      let pairType := Form.prod (eq (app v b) x) (app p v)
      let t := pair d v (pair pairType (fst (snd w)) test)
      pair (Form.sum d fun v' => app r (fst v')) t (fst z)

theorem supplyChecked : Every .empty (supplyBody 0) (supplyType 0) :=
  validate (by unfold accepts; decide +kernel)
end RSTT.FlatParameters.Derivation.MarkedRows
