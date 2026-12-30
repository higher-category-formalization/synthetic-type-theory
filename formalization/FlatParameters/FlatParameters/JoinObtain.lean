import FlatParameters.JoinCone

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

def onRestricted (p q t l r g a f : Form) :=
  lam p fun x => lam q fun y =>
    let v := app l x
    let w := app r y
    let e := edge p q g x y
    readPath t a v w e (app f v) (app f w) (Induction.action 0 t (const t a) f v w e)

def derivedType := span 0 all fun p q t l r g =>
  all (U 0) fun a => all (arr t a) fun f => all a fun z =>
    arr (leg t z f)
      (pointed p q a (restrictTo p l f) (restrictTo q r f) (onRestricted p q t l r g a f))

def obtainCone :=
  lam naturalType fun n => span 0 lam fun p q t l r g =>
  lam (U 0) fun a => lam (arr t a) fun f => lam a fun z => lam (leg t z f) fun h =>
    let u := restrictTo p l f
    let v := restrictTo q r f
    let w := onRestricted p q t l r g a f
    let b := restrictTo p l h
    let c := restrictTo q r h
    let d := lam p fun x => lam q fun y =>
      three (five n t a f z h) (app l x) (app r y) (edge p q g x y)
    pair (pointed p q a u v w) z (packCone p q a u v w z b c d)

theorem obtainChecked : Every .empty (obtainCone 0) (arr naturalType derivedType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Seam
