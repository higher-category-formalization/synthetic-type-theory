import FlatParameters.RelativeGlueSquare

/-! Endpoint coherence for the comparison of chosen lifts.
Keep the specified path from the source of the chosen edge. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def asFiber (a h x : Form) :=
  pair (Form.fiber a h (app h x)) x (refl (app h x))
def based (a b h x y z : Form) :=
  Form.sum (eq (app h x) y) fun p =>
    eq (carry 0 b (lam b (Form.fiber a h)) (app h x) (asFiber a h x) y p) z
def pathTo (a b h x w : Form) :=
  all b fun y => all (eq (app h w) y) fun p =>
    based a b h x y (pair (Form.fiber a h y) w p)

def basis := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun h =>
  all a fun x => all a fun w => arr (eq x w) (pathTo a b h x w)

def source := lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun h =>
  lam a fun x => lam a fun w => lam (eq x w) fun e =>
    let y := app h x
    let v := asFiber a h x
    let step := lam b fun z => lam (eq y z) fun p =>
      based a b h x z (pair (Form.fiber a h z) x p)
    let init := pair (based a b h x y v) (refl y) (refl v)
    let first := lam b fun z => lam (eq y z) fun p => induction 0 b y step init z p
    let m := lam a fun z => lam (eq x z) fun _ => pathTo a b h x z
    induction 0 a x m first w e

theorem sourceReady : Every .empty (source 0) (basis 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GlueLift
