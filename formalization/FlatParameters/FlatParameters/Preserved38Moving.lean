import FlatParameters.Preserved38Frame
import FlatParameters.Preserved38Induction
import FlatParameters.Fiber38Map

/-! Apply endpoint induction twice. The inner motive includes the
preserving map itself, so transport preserves its specified action.
The outer motive quantifies over a large family of target endpoints. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Moving
open GluingHorn (mapTo)
open GlueLift (mapType markMap)
open VerticalTransport (constantAt)
open RelativeGluing (familyMap)
open Ends (pointwise)

def data (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun l => bind i fun r => bind (mapType i) fun m =>
  bind (U 1) fun x => bind (arr x (U 0)) fun d => bind x fun a => bind x fun b =>
  bind (constantAt i m (app d a)) fun sa => bind (constantAt i m (app d b)) fun sb =>
  bind (Frame.lifts i l m (app d a)) (body i l r m x d a b sa sb)

def atEnd (x d a b u p v q h j : Form) :=
  Fiber38.move x d (app u j) (app v j) a b (app h j) (app p j) (app q j)
def test (i l r m x d a b u p v q : Form) :=
  let s := mapTo i d u
  let t := mapTo i d v
  all (familyMap i s t) fun h => arr (markMap i m i s t h)
    (eq (atEnd x d a b u p v q h l) (atEnd x d a b u p v q h r))
def first (i l r m x d a b u p : Form) :=
  all (arr i x) fun v => all (pointwise i b v) (test i l r m x d a b u p v)
def initial (i l r m x d a b : Form) :=
  test i l r m x d a b (const i a) (const i (refl a)) (const i b) (const i (refl b))
def baseType := data all fun i l r m x d a b _ _ _ => initial i l r m x d a b
def base := lam Frame.goal fun k => data lam fun i l r m _ d a b sa sb w =>
  lam (arr i (arr (app d a) (app d b))) fun h =>
  lam (Frame.lines i m (app d a) (app d b) h) fun u =>
    six (six k i l m (app d a) (app d b) sa) sb w h u l r
def baseArgs := arr Frame.goal baseType
theorem baseChecked : Every .empty (base 0) (baseArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def baseOp := Expr.two .app (base 0) Frame.op
theorem baseReady : Every .empty baseOp (baseType 0) := baseChecked.app Frame.ready

def goal := data all fun i l r m x d a b _ _ _ =>
  all (arr i x) fun u => all (pointwise i a u) (first i l r m x d a b u)
def proof := lam (Ends.rule 1) fun outer => lam (Ends.rule 0) fun inner => lam baseType fun k =>
  data lam fun i l r m x d a b sa sb w =>
    let fixed := five (six k i l r m x d) a b sa sb w
    let varyTarget := lam (arr i x) fun v => lam (pointwise i b v)
      (test i l r m x d a b (const i a) (const i (refl a)) v)
    let varySource := lam (arr i x) fun u => lam (pointwise i a u) (first i l r m x d a b u)
    five outer i x a varySource (five inner i x b varyTarget fixed)
def args := arr (Ends.rule 1) (arr (Ends.rule 0) (arr baseType goal))
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (evaluate (proof 0) (Ends.eliminate 1) (Ends.eliminate 0)) baseOp
theorem typed (Γ : Env) : Judges Γ op (goal 0) :=
  (((proofChecked.closed 0 Γ).app (Ends.eliminateTyped Γ 1 (.inr rfl))).app
    (Ends.eliminateTyped Γ 0 (.inl rfl))).app (baseReady.closed 0 Γ)

end Moving
end RSTT.FlatParameters.Derivation.Preserved38
