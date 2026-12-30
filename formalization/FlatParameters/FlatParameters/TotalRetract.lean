import FlatParameters.TotalReach

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def result (s t f d : Script) := piT t fun y => arr (contr (app d y)) (contr (fiberT s f y))
def concludeType (n : Nat) := arr (reachType n) (parameters n piT fun s t f d r e =>
  arr (origin s f d r e) (result s t f d))
def conclude (n : Nat) := lam (reachType n) fun lift => parameters n lam fun s t f d r e =>
  lam (origin s f d r e) fun k => lam t fun y => lam (contr (app d y)) fun c =>
    let a := fiberT s f y
    let j := app e y
    let z := app j (fst c)
    let u := app (app (app (app (app (app (app (app lift s) t) f) d) r) e) k) y
    pair (contr a) z (lam a fun w =>
      let v := app (app r y) w
      let b := app j v
      let h := lam a fun x => lam (path b x) fun _ => path z x
      elim n a b h (ap j (app (snd c) v)) w (app u w))
theorem concludeChecked0 : Every .empty (conclude 0).read (concludeType 0).read :=
  verified (t:=conclude 0) (a:=concludeType 0) 100 (by unfold derivable; decide +kernel)

theorem concludeChecked1 : Every .empty (conclude 1).read (concludeType 1).read :=
  verified (t:=conclude 1) (a:=concludeType 1) 100 (by unfold derivable; decide +kernel)



def contractType (n : Nat) := parameters n piT fun s t f d r e =>
  arr (origin s f d r e) (result s t f d)
def retractOp (n : Nat) := Expr.two .app (conclude n).read (reach n).read
theorem contractSmall : Every .empty (retractOp 0) (contractType 0).read :=
  concludeChecked0.app reachChecked0
theorem contractLarge : Every .empty (retractOp 1) (contractType 1).read :=
  concludeChecked1.app reachChecked1
end TotalContraction
end RSTT.FlatParameters.Derivation
