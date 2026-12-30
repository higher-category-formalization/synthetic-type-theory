import FlatParameters.DisjunctionRule
import FlatParameters.Cocone

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Naturality for a cone into a constant family. The path over
a base path is the path-induction operation in the pushout rule. -/

def pathOver (t a x y e u v : Form) := over 0 t (const t a) x u y v e

def liftPath (t a x y e u v h : Form) := Push.ordinary 0 t a x y u v e h

def readPath (t a x y e u v h : Form) :=
  app (induction 0 t x (lam t fun z => lam (eq x z) fun p =>
    arr (pathOver t a x z p u v) (eq u v)) (lam (eq u v) id) y e) h

def decode (t a x y e u v h : Form) :=
  readPath t a x y e u v (liftPath t a x y e u v h)

def roundTrip :=
  lam (U 0) fun t => lam (U 0) fun a => lam t fun x => lam t fun y =>
  lam (eq x y) fun e => lam a fun u => lam a fun v => lam (eq u v) fun h =>
    induction 0 t x (lam t fun w => lam (eq x w) fun z =>
      eq (decode t a x w z u v h) h) (refl h) y e

def roundTripType :=
  all (U 0) fun t => all (U 0) fun a => all t fun x => all t fun y =>
  all (eq x y) fun e => all a fun u => all a fun v => all (eq u v) fun h =>
    eq (decode t a x y e u v h) h

theorem roundTripChecked : Every .empty (roundTrip 0) (roundTripType 0) :=
  validate (by unfold accepts; decide +kernel)

def leg (p v f : Form) := all p fun x => eq v (app f x)
def square (a z u v b c d : Form) := eq (chain 0 a z u v b d) c

def naturality (t a f z h x y e : Form) :=
  let u := app f x
  let v := app f y
  let m := Induction.action 0 t (const t a) f x y e
  square a z u v (app h x) (app h y) (readPath t a x y e u v m)

def natural :=
  lam (U 0) fun t => lam (U 0) fun a => lam (arr t a) fun f => lam a fun z =>
  lam (leg t z f) fun h => lam t fun x => lam t fun y => lam (eq x y) fun e =>
    induction 0 t x (lam t fun w => lam (eq x w) (naturality t a f z h x w))
      (refl (app h x)) y e

def naturalType :=
  all (U 0) fun t => all (U 0) fun a => all (arr t a) fun f => all a fun z =>
  all (leg t z f) fun h => all t fun x => all t fun y => all (eq x y) (naturality t a f z h x y)

theorem naturalChecked : Every .empty (natural 0) (naturalType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Seam
