import FlatParameters.EdgeExchange

/-! Test a marked section by evaluating at its varying height.
Pass this test back and forth across a marked restriction equivalence. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Matching (iffT)
def endMap (b i o m r v d t : Form) := lam b fun y =>
  lam (parameter i o m (app v y) (app d y) (app t y)) fun u =>
    two u (app v y) (app r (app v y))
def test (b i o m r v d t : Form) :=
  criterion b (parameters b i o m v d t) (markedHeight b o v d t) (endMap b i o m r v d t)
def bound (i m : Form) := all i fun u => Horn.ord m u u
def tested (a b j i o m r v d t : Form) :=
  iffT (test b i o m r v d t)
    (criterion a (slice a j (parameters b i o m v d t)) (slice a j (markedHeight b o v d t)) (slice a j (endMap b i o m r v d t)))
def sample (i o m r a b j z : Form) :=
  all (arrow b) fun d => all (rows b d) fun t => all (arr b i) fun v =>
  arr (app z (markedHeight b o v d t)) (tested a b j i o m r v d t)
def tape (i o m r : Form) :=
  all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  sample i o m r a b j (ortho a b j)
def byRelation (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun o => k (GluingHorn.op i) fun m => k (bound i m) fun r =>
  k (U 0) fun a => k (U 0) fun b => k (arr a b) fun j => k (arrow (arrow b)) fun z =>
  k (compare b z a j) fun sq => k (expansion i o m b z) (body i o m r a b j z sq)
def overRel := byRelation lam fun i o m r _ b _ z sq exp =>
  lam (arrow b) fun d => lam (rows b d) fun t => lam (arr b i) fun v =>
  lam (app z (markedHeight b o v d t)) fun e =>
    let p := parameters b i o m v d t
    let q := markedHeight b o v d t
    let f := endMap b i o m r v d t
    five sq p q f (four exp d t v e) e
def overType := byRelation all fun i o m r a b j z _ _ => sample i o m r a b j z
theorem overChecked : Every .empty (overRel 0) (overType 0) :=
  validate (by unfold accepts; decide +kernel)

def tapeBody := lam overType fun step => lam exchange fun sq => lam (U 0) fun i => lam i fun o =>
  lam (GluingHorn.op i) fun m => lam (bound i m) fun r =>
  lam (atMaps (expansion i o m)) fun exp =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
    four (six step i o m r a b) j (ortho a b j) (three sq a b j) (three exp a b j)
def tapeArgs := arr exchange (all (U 0) fun i => all i fun o =>
  all (GluingHorn.op i) fun m => all (bound i m) fun r =>
  arr (atMaps (expansion i o m)) (tape i o m r))
theorem tapeChecked : Every .empty (tapeBody 0) (arr overType tapeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def tapeStart := Expr.two .app (tapeBody 0) (overRel 0)
theorem tapeReady : Every .empty tapeStart (tapeArgs 0) := tapeChecked.app overChecked

def self := constant .leSelf
def tapeOp := Expr.two .app (evaluate (evaluate (.two .app tapeStart exchangeOp)
  (I 0) (lo 0)) (meet 0) (self 0)) expansionOp
theorem tapeTyped (Γ : Env) : Judges Γ tapeOp (tape I lo meet self 0) := by
  have h : Judges Γ tapeStart (tapeArgs 0) := tapeReady.closed 0 Γ
  have k := ((h.app (exchangeTyped Γ)).app (.basic .interval)).app (.basic .lo)
  exact ((k.app (.basic .meet)).app (.basic .leSelf)).app (expansionTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
