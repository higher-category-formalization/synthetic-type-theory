import FlatParameters.Glue36Lines

/-! A path between the inputs of a fiber gives the corresponding path of dependent pairs. Insert a backtracking path at the target, retaining its higher homotopy. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Anchor
def splice (d a y w p h l : Form) :=
  chain 0 d a y w p (chain 0 d y a w (back 0 d a y h) l)
def moved (a f y x p z e : Form) :=
  carry 0 a (lam a fun u => eq (app f u) y) x p z e
def adjusted (a d f y x p z e h w l : Form) :=
  splice d (app f z) y w (moved a f y x p z e) h l
def result (a d f y x p z e : Form) := all (eq (app f z) y) fun h =>
  let fiber := Form.fiber a f y
  eq (pair fiber x p) (pair fiber z (adjusted a d f y x p z e h y h))
def data (k : Disjunction.Binder) (b : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun d => k (arr a d) fun f =>
  k d fun y => k a fun x => k (eq (app f x) y) (b a d f y x)
def start := data all fun a d f y x p => result a d f y x p x (refl x)
def proof := data lam fun a d f y x p => lam (eq (app f x) y) fun h =>
  let fiber := Form.fiber a f y
  let v := lam (eq y y) fun k => pair fiber x (chain 0 d (app f x) y y p k)
  let inv := back 0 (eq y y) (chain 0 d y (app f x) y (back 0 d (app f x) y h) h)
    (refl y) (Disjunction.undo 0 d (app f x) y h)
  ap v (app (lam (eq (refl y) (chain 0 d y (app f x) y (back 0 d (app f x) y h) h)) id) inv)
theorem initial : Every .empty (proof 0) (start 0) :=
  validate (by unfold accepts; decide +kernel)

def rule := data all fun a d f y x p => all a fun z => all (eq x z) (result a d f y x p z)
def extend := lam start fun beginAt => data lam fun a d f y x p =>
  lam a fun z => lam (eq x z) fun e =>
    let m := lam a fun u => lam (eq x u) (result a d f y x p u)
    induction 0 a x m (six beginAt a d f y x p) z e
theorem inductiveReady : Every .empty (extend 0) (arr start rule 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (extend 0) (proof 0)
theorem ready : Every .empty op (rule 0) := inductiveReady.app initial
end Anchor

end RSTT.FlatParameters.Derivation.Glue36
