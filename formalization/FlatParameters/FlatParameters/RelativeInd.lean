import FlatParameters.HornCoherentOpen
import FlatParameters.Happly

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Path induction along an equivalence with the right target fixed.
The comparison is obtained from contractibility of the specified fiber. -/

def atImage (f t u : Form) := eq (app f u) (app f t)
def cases (x f t : Form) := all x fun u => arr (atImage f t u) (U 0)

def eqInd :=
  lam (U 0) fun x => lam (U 0) fun y => lam (arr x y) fun f =>
  lam (isEquiv x y f) fun e => lam x fun t => lam (cases x f t) fun m =>
  lam (two m t (refl (app f t))) fun k => lam x fun u => lam (atImage f t u) fun p =>
    let b := Form.fiber x f (app f t)
    let d := lam b fun z => two m (fst z) (snd z)
    let s := app e (app f t)
    let i := pair b t (refl (app f t))
    let j := pair b u p
    let q := chain 0 b i (fst s) j (back 0 b (fst s) i (app (snd s) i)) (app (snd s) j)
    carry 0 b d i k j q

def eqIndType :=
  all (U 0) fun x => all (U 0) fun y => all (arr x y) fun f =>
  arr (isEquiv x y f) (all x fun t => all (cases x f t) fun m =>
  arr (two m t (refl (app f t))) (all x fun u => all (atImage f t u) (two m u)))

theorem eqIndChecked : Every .empty (eqInd 0) (eqIndType 0) :=
  validate (by unfold accepts; decide +kernel)

def links (a f g : Form) := all a fun i => eq (app f i) (app g i)
def pointed (a f : Form) := lam a fun i => refl (app f i)
def pointwise (a d f g : Form) :=
  let t := all a (app d)
  lam (eq f g) fun p =>
    carry 0 t (lam t (links a f)) f (pointed a f) g p

def strong :=
  all (U 0) fun a => all (arr a (U 0)) fun d =>
  let t := all a (app d)
  all t fun f => all t fun g =>
    isEquiv (eq f g) (links a f g) (pointwise a d f g)

theorem strongChecked : Every .empty strongProof.read (strong 0) := strongTyped

end RSTT.FlatParameters.Derivation.Relative
