import FlatParameters.ArrowAtLine
import FlatParameters.Diagram38Typing

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace ArrowIdentity
open RelativeGluing (Map Product Glue)
open Diagram38 (R decode)
open Transpose (add)


namespace Over
open VerticalTransport.Open
def lemmaOp := Disjunction.two takePoint selectLine (Disjunction.two VerticalTransport.Open.prepared selectLine (TT.Form.app p u))
theorem ready : Every VerticalTransport.Open.point.env (lemmaOp 19) (obligation selectLine 19) := by
  have t := chooseRaw.conv choiceSorted choiceBeta
  exact (takeReady.app t).app ((prepare.app t).app (keepRaw.conv keepSorted keepBeta))
def localData (x f g h w : Expr) : Sub := add (MarkedRows.fourArgs x f g h) w
def line := packed b e A C H selectLine
def readOut (x f g h w : Expr) := Expr.two .ident
  (Display.eval (Diagram38.decode x (Glue x f g h) w)) (Display.eval (R x f g h))
def raw := (fun (x f g h w : TT.Form) => TT.Form.eq
  (packed TT.Form.lo TT.Form.hi (TT.Form.app f (TT.Form.free 5))
    (TT.Form.app g (TT.Form.free 5)) (TT.Form.app h (TT.Form.free 5))
    (VerticalTransport.along TT.Form.I TT.Form.lo GlueLift.unpack x f g h w (TT.Form.free 5)))
  (record (TT.Form.app f (TT.Form.free 5)) (TT.Form.app g (TT.Form.free 5))
    (TT.Form.app h (TT.Form.free 5)))) (TT.Form.free 0) (TT.Form.free 1) (TT.Form.free 2)
      (TT.Form.free 3) (TT.Form.free 4) 6
theorem rawEq (x f g h a c w p : Expr) :
    sub (lift (add (add (VerticalTransport.args x f g h a c) w) p)) (obligation selectLine 19) =
    (ArrowIdentity.point TT.Form.I TT.Form.lo TT.Form.hi 0).fn
      (sub (lift (localData x f g h w)) raw) := by
  have v : obligation selectLine 19 = (ArrowIdentity.point i b e 19).fn
      (TT.Form.eq line (record A C H) 19) := rfl
  rw [v,sub_fn]
  rfl
def finished := readOut (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)
theorem computation : Conv raw finished :=
  ((conversion _ _ 70).get (by decide +kernel)).down
theorem atValues (x f g h w : Expr) :
    Conv (sub (lift (localData x f g h w)) raw) (readOut x f g h w) := by
  have v := computation.subst (lift (localData x f g h w))
  simp only [finished,readOut,Display.eval,sub,sub_wk,Diagram38.sub_decode,Diagram38.sub_R,
    RelativeGluing.sub_Glue] at v
  exact v
end Over
end ArrowIdentity
end RSTT.FlatParameters.Derivation
