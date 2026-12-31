import FlatParameters.Preserved38Moving
import FlatParameters.SingletonMapRule

/-! The two line comparisons are extracted from the given endpoint
witnesses of a line of arrows. Supply stationarity from the Segal and
Rezk predicates on the decoded types and the chosen source lift. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Fiber
open GlueLift (markMap atLines)
open RelativeGluing (atEach)
open GluingHorn (mapTo)

def edge (q j : Form) := fst (app q j)
def side (i q k : Form) := lam i fun j => app (edge q j) k
def run (i q h : Form) := lam i fun j => app h (edge q j)
def family (i q d k : Form) := mapTo i d (side i q k)
def assumption (i l r m d h q : Form) :=
  markMap i m i (family i q d l) (family i q d r) (run i q h)
def statement (i l r m x d : Form) :=
  all (Fiber38.action i l r x d) fun h => all x fun a => all x fun b =>
  all (arr i (Fiber38.paths i l r x a b)) fun q =>
    let f := two (six Fiber38.rawMap i l r x d h) a b
    arr (assumption i l r m d h q) (eq (app f (app q l)) (app f (app q r)))
def params (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun l => bind i fun r =>
  bind (GlueLift.mapType i) fun m => bind (arr (U 0) (U 0)) fun s =>
  bind (arr (U 0) (U 0)) fun z => bind (GlueLift.pred i) fun k =>
  bind (VerticalTransport.stable i m s z) fun stable => bind (GlueLift.decode i l m k) fun read =>
  bind (U 1) fun x => bind (arr x (U 0)) fun d =>
  bind (atEach x s d) fun seg => bind (atEach x z d) fun rez =>
  bind (atLines i x k d) (body i l r m s z k stable read x d seg rez)
def goal := params all fun i l r m _ _ _ _ _ x d _ _ _ => statement i l r m x d
def proof := lam Moving.goal fun move =>
  params lam fun i l r m _ _ _ stable read x d seg rez lifts =>
  lam (Fiber38.action i l r x d) fun h => lam x fun a => lam x fun b =>
  lam (arr i (Fiber38.paths i l r x a b)) fun q =>
    let stat := fun y => three stable (app d y) (app seg y) (app rez y)
    let chosen := two read (const i (app d a)) (app lifts (const i a))
    let f := five (six move i l r m x d) a b (stat a) (stat b) chosen
    let p := lam i fun j => fst (snd (app q j))
    let u := lam i fun j => snd (snd (app q j))
    five f (side i q l) p (side i q r) u (run i q h)
def args := arr Moving.goal goal
theorem checked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) Moving.op
theorem typed (Γ : Env) : Judges Γ op (goal 0) :=
  (checked.closed 0 Γ).app (Moving.typed Γ)

end Fiber
end RSTT.FlatParameters.Derivation.Preserved38
