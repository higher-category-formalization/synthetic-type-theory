import FlatParameters.RelativeRepair

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Agreement on the corner can be imposed when one of the
comparison families takes values in a constant endpoint. -/

def acrossArgs (bind : Disjunction.Binder) (left : Bool)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form) :=
  bind (U 0) fun a => bind a fun i => bind (U 0) fun t =>
  bind (arr a t) fun f => bind (arr a t) fun g =>
  bind t fun x => bind t fun y =>
  let u := app f i
  let v := app g i
  let p₀ := if left then eq u x else eq x u
  let p₁ := if left then eq v y else eq y v
  bind p₀ fun p => bind p₁ fun q => bind (eq x y) fun z =>
  let d := lam a fun j => eq (app f j) (app g j)
  bind (adjustable a i d) (body a i t f g x y p q z d)

def constraint (left : Bool) (t u v x y p q z k : Form) :=
  if left then squareAt t u v x y p q k z
  else squareAt t x y u v p q z k

def imposeEdge (left : Bool) :=
  lam (if left then completeLeftType else completeRightType) fun c =>
  lam imposeType fun s =>
  acrossArgs lam left fun a i t f g x y p q z d h =>
    let u := app f i
    let v := app g i
    let k := if left then three (five c t u v x y) p q z else three (five c t x y u v) p q z
    let m := lam (eq u v) (constraint left t u v x y p q z)
    six s a i d m h k

def imposeEdgeType (left : Bool) :=
  acrossArgs all left fun a i t f g x y p q z _ _ =>
    sum (links a f g) fun h => constraint left t (app f i) (app g i) x y p q z (app h i)

def edgeInputs (left : Bool) := arr (if left then completeLeftType else completeRightType)
  (arr imposeType (imposeEdgeType left))

theorem imposeLeftChecked : Every .empty (imposeEdge true 0) (edgeInputs true 0) :=
  validate (by unfold accepts; decide +kernel)

theorem imposeRightChecked : Every .empty (imposeEdge false 0) (edgeInputs false 0) :=
  validate (by unfold accepts; decide +kernel)

def reviseL := two (imposeEdge true) completeLeft impose
def reviseR := two (imposeEdge false) completeRight impose
theorem reviseLChecked : Every .empty (reviseL 0) (imposeEdgeType true 0) :=
  (imposeLeftChecked.app completeLeftChecked).app imposeChecked
theorem reviseRChecked : Every .empty (reviseR 0) (imposeEdgeType false 0) :=
  (imposeRightChecked.app completeRightChecked).app imposeChecked

end RSTT.FlatParameters.Derivation.Relative
