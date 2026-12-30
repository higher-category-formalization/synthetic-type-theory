import FlatParameters.JoinObtain
import FlatParameters.JoinCarry

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Apply the three-field recursor to pointed cones. -/

def projected (p q t l r g a u v h : Form) := lam p fun x => lam q fun y =>
  readPath t a (app l x) (app r y) (edge p q g x y) (app u x) (app v y) (edge p q h x y)

def proveOnAll :=
  lam descendType fun d => lam derivedType fun build =>
  span 0 lam fun p q t l r g => lam (rule 0 p q t l r g) fun s =>
  lam t fun z => lam (mere t) fun prop => lam (U 0) fun a =>
    let m := multiple lam p q t l r g a fun u v h =>
      pointed p q a u v (projected p q t l r g a u v h)
    let h := lam (arr t a) fun f =>
      let k := lam t fun i => ap f (two prop z i)
      four (six build p q t l r g) a f (app f z) k
    four (six d p q t l r g) s a m h

def evaluationType := span 0 all fun p q t l r g =>
  arr (rule 0 p q t l r g) (arr t (arr (mere t) (all (U 0) fun a =>
    multiple all p q t l r g a fun u v h =>
      pointed p q a u v (projected p q t l r g a u v h))))

theorem proveOnAllChecked : Every .empty (proveOnAll 0)
    (arr descendType (arr derivedType evaluationType) 0) :=
  validate (by unfold accepts; decide +kernel)

def onAll := two proveOnAll descending (app obtainCone natural)
theorem onAllChecked : Every .empty (onAll 0) (evaluationType 0) :=
  (proveOnAllChecked.app descendingReady).app (obtainChecked.app naturalChecked)

end RSTT.FlatParameters.Derivation.Seam
