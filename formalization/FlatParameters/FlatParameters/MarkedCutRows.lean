import FlatParameters.MarkedFixed
import FlatParameters.MarkedReplacement

/-! Given witnesses on the zero predicate at the source, first cut
each family, then recover the desired matching data by retraction. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow atMaps ortho atEach)
set_option maxRecDepth 31000
set_option maxHeartbeats 7400000

def cut (t s r q : Form) := all (arrow t) fun d => arr (atEach t s d)
  (arr (app r d) (app r (lam t fun i => arr (app q i) (app d i))))
def parts (t q : Form) := all t fun i => arrow (app q i)
def sections (t q d : Form) := lam t fun i => all (app q i) (app (app d i))
def agrees (t q d e : Form) := all t fun i => all (app q i) fun u => eq (two d i u) (app e i)
def constantRows (t s r q : Form) := all (parts t q) fun d => all (arrow t) fun e =>
  arr (atEach t s e) (arr (app r e) (arr (agrees t q d e) (app r (sections t q d))))
def restrictArgs := all (U 0) fun t => all (arr (U 0) (U 0)) fun s =>
  all (predicate t) fun r => all (arrow t) fun q => arr (cut t s r q) (constantRows t s r q)
def restrictBody := lam move fun shift => lam (Distribute.change all) fun vary =>
  lam (U 0) fun t => lam (arr (U 0) (U 0)) fun s => lam (predicate t) fun r => lam (arrow t) fun q =>
  lam (cut t s r q) fun trim => lam (parts t q) fun d => lam (arrow t) fun e =>
  lam (atEach t s e) fun h => lam (app r e) fun k => lam (agrees t q d e) fun p =>
    let c := lam t fun i => arr (app q i) (app e i)
    let eqn := lam t fun i =>
      let a := app q i
      let l := const a (app e i)
      let m := app d i
      let w := four vary a m l (app p i)
      back 1 (U 0) (all a (app m)) (arr a (app e i)) w
    six shift t r c (sections t q d) eqn (three trim e h k)
def restrictType := arr move (arr (Distribute.change all) restrictArgs)

def openGate (t s q z : Form) := all t fun i => arr (app q i) (all (U 0) fun d =>
  arr (app s d) (gate z d))
def smallParts (t s q d : Form) := all t fun i => all (app q i) fun u => app s (two d i u)
def descend (t s r q z : Form) := all (parts t q) fun d => arr (smallParts t s q d)
  (arr (arr z (app r (sections t q d))) (app r (sections t q d)))
def descendArgs := all (U 0) fun t => all (arr (U 0) (U 0)) fun s =>
  all (predicate t) fun r => all (arrow t) fun q => all (U 0) fun z =>
    arr (gates t r) (arr (openGate t s q z) (descend t s r q z))
def descendBody := lam gatePi fun close =>
  lam (U 0) fun t => lam (arr (U 0) (U 0)) fun s => lam (predicate t) fun r =>
  lam (arrow t) fun q => lam (U 0) fun z => lam (gates t r) fun down =>
  lam (openGate t s q z) fun g => lam (parts t q) fun d => lam (smallParts t s q d) fun sm =>
    let u := lam t fun i => four close z (app q i) (app d i)
      (lam (app q i) fun x => four g i x (two d i x) (two sm i x))
    three down z (sections t q d) u

theorem restrictChecked : Every .empty (restrictBody 0) (restrictType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem descendChecked : Every .empty (descendBody 0) (arr gatePi descendArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def restrictOp := evaluate (restrictBody 0) moveOp Distribute.onPi
def descendOp := Expr.two .app (descendBody 0) gatePiOp
theorem restrictTyped (Γ : Env) : Judges Γ restrictOp (restrictArgs 0) := by
  have h : Judges Γ (restrictBody 0) (restrictType 0) := restrictChecked.closed 0 Γ
  exact (h.app (moveTyped Γ)).app (Distribute.piTyped Γ)
theorem descendReady : Every .empty descendOp (descendArgs 0) := descendChecked.app gatePiReady

def atGates := lam gatesType fun k => lam (atMaps fixed) fun power =>
  lam (atMaps retracts) fun ret => lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
    four k b (ortho a b j) (three power a b j) (three ret a b j)
def atGateType := arr gatesType (arr (atMaps fixed) (arr (atMaps retracts) (atMaps gates)))
theorem atGatesChecked : Every .empty (atGates 0) (atGateType 0) :=
  validate (by unfold accepts; decide +kernel)
def gateAt := Expr.two .app (evaluate (atGates 0) (gatesTerm 0) productOp) GluingHorn.rowOp
theorem gateAtTyped (Γ : Env) : Judges Γ gateAt (atMaps gates 0) := by
  have h : Judges Γ (.two .app (atGates 0) (gatesTerm 0))
      (arr (atMaps fixed) (arr (atMaps retracts) (atMaps gates)) 0) :=
    (atGatesChecked.app gatesChecked).closed 0 Γ
  exact (h.app (productTyped Γ)).app (retractsTyped Γ)
end RSTT.FlatParameters.Derivation.MarkedRows
