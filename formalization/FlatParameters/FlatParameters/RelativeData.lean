import FlatParameters.RelativeMeeting
import FlatParameters.RelativeGridLaws

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! A family on the triangle, in coordinates. The overlap is
specified by a path over the order proof at (1,0). -/

def faceArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r =>
  bind (all a fun i => all a fun j => arr (ord m j i) (U 0)) (body a b e m s v w r)

def alongL (a b v d : Form) := all a fun i => three d i b (app v i)
def alongR (a e w d : Form) := all a fun j => three d e j (app w j)
def atCorner (b e m v w r d l k : Form) :=
  let i := app v e
  let j := app w b
  over 0 (ord m b e) (two d e b) i (app l e) j (app k b) (four r b e i j)

def prescriptions (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form) :=
  faceArgs bind fun a b e m s v w r d =>
  bind (alongL a b v d) fun l => bind (alongR a e w d) fun k =>
    bind (atCorner b e m v w r d l k) (body a b e m s v w r d l k)

def extensionsL (a b m v d l : Form) :=
  all a fun i => anchored (ord m b i) (two d i b) (app v i) (app l i)
def extensionsR (a e m w d k : Form) :=
  all a fun j => anchored (ord m j e) (two d e j) (app w j) (app k j)

def generators :=
  lam extendAtType fun f =>
  faceArgs lam fun a b e m _ v w r d =>
  lam (alongL a b v d) fun l => lam (alongR a e w d) fun k =>
    let u := lam a fun i => five f (ord m b i) (two r b i) (two d i b) (app v i) (app l i)
    let z := lam a fun j => five f (ord m j e) (two r j e) (two d e j) (app w j) (app k j)
    pair (Form.prod (extensionsL a b m v d l) (extensionsR a e m w d k)) u z

def generatorsType := faceArgs all fun a b e m _ v w _ d =>
  all (alongL a b v d) fun l => all (alongR a e w d) fun k =>
    Form.prod (extensionsL a b m v d l) (extensionsR a e m w d k)

theorem generatorsChecked : Every .empty (generators 0) (arr extendAtType generatorsType 0) :=
  validate (by unfold accepts; decide +kernel)

def generated := app generators extendAt
theorem generatedChecked : Every .empty (generated 0) (generatorsType 0) :=
  generatorsChecked.app extendAtChecked

end RSTT.FlatParameters.Derivation.Relative
