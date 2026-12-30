import FlatParameters.MarkedFiberRows
import FlatParameters.MarkedCutRows
import FlatParameters.MarkedSimplicial

/-! The varying and constant marked fibers are both simplicial. Their
comparison is induced by the actual paths in the chosen lifts. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow atEach familyMap)
open MarkDistribution (mark)
set_option maxRecDepth 32000
set_option maxHeartbeats 7900000

def baseRows (t w g y : Form) := all t fun i => mark (app w i) (app g i) (app y i)
def fiberPoint (f h y i : Form) := Form.fiber (app f i) (app h i) (app y i)
def slots (t f h y q : Form) := all t fun i => arr (app q i) (fiberPoint f h y i)
def part (t w f g h y m i : Form) := fun u =>
  data t w f g h y i u (fst (app m i)) (snd (app m i))
def fields (t w f g h y m q v : Form) :=
  lam t fun i => lam (app q i) fun a => part t w f g h y m i (two v i a)
def fiberRow (t w f g h y m u : Form) :=
  lam t fun i => part t w f g h y m i (app u i)
def agreement (t q v u : Form) := all t fun i =>
  all (app q i) fun a => eq (two v i a) (app u i)
def slotData (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  b (U 0) fun t => b (arrow t) fun w => b (arrow t) fun f => b (arrow t) fun g =>
  b (familyMap t f g) fun h => b (rows t g) fun y => b (baseRows t w g y) (body t w f g h y)
def agreementRule := slotData all fun t w f g h y m =>
  all (arrow t) fun q => all (slots t f h y q) fun v => all (alongFiber t f h y) fun u =>
  arr (agreement t q v u) (agrees t q (fields t w f g h y m q v) (fiberRow t w f g h y m u))
def agreementBody := slotData lam fun t w f g h y m =>
  lam (arrow t) fun q => lam (slots t f h y q) fun v => lam (alongFiber t f h y) fun u =>
  lam (agreement t q v u) fun p => lam t fun i => lam (app q i) fun a =>
    ap (lam (fiberPoint f h y i) (part t w f g h y m i)) (two p i a)

def simplePoints (t w f g h y m s : Form) := all t fun i => all (fiberPoint f h y i) fun u =>
  app s (part t w f g h y m i u)
def pointRule (s : Form) := slotData all fun t w f g h y m =>
  arr (atEach t s f) (arr (atEach t s g) (simplePoints t w f g h y m s))
def pointBody := lam (arr (U 0) (U 0)) fun s => lam (simpleRule s) fun loc =>
  slotData lam fun t w f g h y m =>
  lam (atEach t s f) fun a => lam (atEach t s g) fun b =>
  lam t fun i => lam (fiberPoint f h y i) fun u =>
    let p := six loc (app w i) (app f i) (app g i) (app h i) (app a i) (app b i)
    four p (app y i) u (fst (app m i)) (snd (app m i))
def pointArgs := all (arr (U 0) (U 0)) fun s => arr (simpleRule s) (pointRule s)
theorem agreementChecked : Every .empty (agreementBody 0) (agreementRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem pointChecked : Every .empty (pointBody 0) (pointArgs 0) :=
  validate (by unfold accepts; decide +kernel)
end RSTT.FlatParameters.Derivation.MarkedRows
