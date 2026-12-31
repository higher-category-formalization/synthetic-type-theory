import FlatParameters.HomSmallCodes

/-! The image of a path with specified endpoints, with transport
along each endpoint identification. The data are indexed by a small
interval i, a large type t, a decoder d and the action m on paths. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def maps (d a b : Form) := arr (app d a) (app d b)
def move (t d u v a b m p q : Form) :=
  let left := carry 0 t (lam t fun x => maps d x v) u m a p
  carry 0 t (lam t fun y => maps d a y) v left b q

def action (i l r t d : Form) :=
  all (arr i t) fun e => maps d (app e l) (app e r)
def boundary (l r e a b : Form) :=
  Form.prod (eq (app e l) a) (eq (app e r) b)
def paths (i l r t a b : Form) :=
  Form.sum (arr i t) fun e => boundary l r e a b
def image (i l r t d m a b : Form) := lam (paths i l r t a b) fun h =>
  let e := fst h
  move t d (app e l) (app e r) a b (app m e) (fst (snd h)) (snd (snd h))

def params (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun l => bind i fun r => bind (U 1) fun t =>
  bind (arr t (U 0)) fun d => bind (action i l r t d) (body i l r t d)
def rawMap := params lam fun i l r t d m => lam t fun a => lam t (image i l r t d m a)
def rawType := params all fun i l r t d _ => all t fun a => all t fun b =>
  arr (paths i l r t a b) (maps d a b)
theorem mapChecked : Every .empty (rawMap 0) (rawType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Fiber38
