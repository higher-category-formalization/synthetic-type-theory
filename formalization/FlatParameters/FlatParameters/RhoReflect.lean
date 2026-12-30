import FlatParameters.RhoFixed

/-! Pass from the map with fixed edge to the homotopy fiber of the original restriction at any particular boundary. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def pointInput (s g k l t r q : Form) :=
  let b := edges s g k l
  all b fun z => arr (app q (fst z)) (contr (Form.fiber t r z))

def reflectType := all (U 0) fun t => all (U 0) fun b => all (arr t b) fun r =>
  all (arr b (U 0)) fun d =>
    let a := Form.sum t fun x => app d (app r x)
    let w := Form.sum b (app d)
    let f := lam a fun x => pair w (app r (fst x)) (snd x)
    all w fun z => arr (contr (Form.fiber a f z)) (contr (Form.fiber t r (fst z)))

theorem reflectReady : Every .empty Vertical.reflectProof.read (reflectType 0) :=
  Vertical.reflectTyped

def data (bind : Disjunction.Binder)
    (c : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun s => bind (U 0) fun g =>
  bind (arr s a) fun k => bind (arr g a) fun l => bind (U 0) fun t =>
  bind (arr t (edges s g k l)) fun r => bind (arr s (U 0)) (c s g k l t r)

def project := lam reflectType fun remove =>
  data lam fun s g k l t r q =>
  lam (FixedHorn.test s g k l t r q) fun h =>
    let b := edges s g k l
    lam b fun z => lam (app q (fst z)) fun v =>
      let y := fst z
      let w := pair (FixedHorn.target b y) z (refl y)
      six remove t b r (FixedHorn.tagAt b y) w (three h y v w)

def pointLaw := data all fun s g k l t r q =>
  arr (FixedHorn.test s g k l t r q) (pointInput s g k l t r q)

theorem projectChecked : Every .empty (project 0) (arr reflectType pointLaw 0) :=
  validate (by unfold accepts; decide +kernel)
def pointOp := Expr.two .app (project 0) Vertical.reflectProof.read
theorem projected : Every .empty pointOp (pointLaw 0) :=
  projectChecked.app reflectReady

end RSTT.FlatParameters.Derivation.Promotion.Rho
