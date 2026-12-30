import FlatParameters.EdgeFrontPaths

/-! Extension of the left triangle backward canonical pullback elements. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open Promotion.Geometry (edges part record)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Front
def along (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  data b fun a s g k l =>
    b (all s fun f => arr (fixed s g k l f) (Form.fiber g l (app k f))) fun d =>
    b (all s fun f => arr (Form.fiber g l (app k f)) (fixed s g k l f)) (body a s g k l d)
def rel (d r f w : Form) := eq (two r f (two d f w)) w
def extend := along all fun _ s g k l d r =>
  arr (all s fun f => all g fun y => all (eq (app k f) (app l y)) fun e =>
    rel d r f (atStart s g k l f y e))
    (all s fun f => all (fixed s g k l f) (rel d r f))
def extendBody := lam eliminate fun elim => along lam fun a s g k l d r =>
  six elim a s g k l (lam s fun f => lam (fixed s g k l f) (rel d r f))
theorem extendChecked : Every .empty (extendBody 0) (arr eliminate extend 0) :=
  validate (by unfold accepts; decide +kernel)
def extendOp := Expr.two .app (extendBody 0) eliminateOp
theorem extendReady : Every .empty extendOp (extend 0) :=
  extendChecked.app eliminateReady

def whole := args all fun a s g k l f =>
  all (fixed s g k l f) (rel (towards a s g k l) (backward a s g k l) f)
def start := args all fun a s g k l f =>
  all g fun y => all (eq (app k f) (app l y)) fun e =>
    rel (towards a s g k l) (backward a s g k l) f (atStart s g k l f y e)
def wholeBody := lam extend fun ex => lam start fun use => data lam fun a s g k l =>
  two (six ex a s g k l (towards a s g k l)) (backward a s g k l) (five use a s g k l)
theorem startChecked : Every .empty (baseStep 0) (arr twice start 0) :=
  validate (by unfold accepts; decide +kernel)
theorem startReady : Every .empty baseOp (start 0) := startChecked.app twiceReady

theorem wholeChecked : Every .empty (wholeBody 0) (arr extend (arr start whole) 0) :=
  validate (by unfold accepts; decide +kernel)
def wholeOp := evaluate (wholeBody 0) extendOp baseOp
theorem wholeReady : Every .empty wholeOp (whole 0) :=
  (wholeChecked.app extendReady).app startReady
end Front

end RSTT.FlatParameters.Derivation.EdgeComposition
