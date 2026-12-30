import FlatParameters.RelativeData

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Apply the square construction to the type of dependent sections
over each order fiber. At the common corner the two sections agree. -/

def preparedArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  prescriptions bind fun a b e m s v w r d l k h =>
  bind (extensionsL a b m v d l) fun x => bind (extensionsR a e m w d k) (body a b e m s v w r d l k h x)

def lineType (a m d : Form) := lam a fun i => lam a fun j =>
  Induction.sections (ord m j i) (two d i j)
def lineMap (a x : Form) := lam a fun i => fst (app x i)
def field (a b e m d x y : Form) :=
  bounded a b e (lineType a m d) (lineMap a x) (lineMap a y)

def gather :=
  lam meetingType fun f => lam evaluatedType fun p =>
  preparedArgs lam fun a b e m s v w r d l k h x y =>
    let i := app v e
    let j := app w b
    let z := six f (ord m b e) (two r b e) (two d e b) i j (four r b e i j)
    let q := five z (app l e) (app k b) h (app x e) (app y b)
    two (six p a b e (lineType a m d) (lineMap a x) (lineMap a y)) q s

def gatherType := preparedArgs all fun a b e m _ _ _ _ d _ _ _ x y =>
  field a b e m d x y

def gatherInputs := arr meetingType (arr evaluatedType gatherType)
theorem gatherChecked : Every .empty (gather 0) (gatherInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def gatherOp := evaluate (gather 0) meetingOp lineOp
theorem gatherTyped (Γ : Env) : Judges Γ gatherOp (gatherType 0) := by
  have h : Judges Γ (gather 0) (gatherInputs 0) := gatherChecked.closed 0 Γ
  have t : Judges Γ meetingOp (meetingType 0) := meetingReady.closed 0 Γ
  exact (h.app t).app (lineTyped Γ)

end RSTT.FlatParameters.Derivation.Relative
