import FlatParameters.RelativeOrder

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! The compatibility between the prescribed values forces
agreement of the two extensions to the whole order fiber. -/

def meetingArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (mere a) fun h => bind (arr a (U 0)) fun d =>
  bind a fun i => bind a fun j => bind (eq i j) fun q =>
  bind (app d i) fun x => bind (app d j) fun y =>
  bind (over 0 a d i x j y q) fun w =>
  bind (anchored a d i x) fun l => bind (anchored a d j y) (body a h d i j q x y w l)

def meeting :=
  lam identifyType fun s =>
  meetingArgs lam fun a h d i j q x y w l r =>
    let f := fst l
    let g := fst r
    let b := app d j
    let u := app g j
    let v := app f j
    let z := carry 0 a d i x j q
    let m := lam (app d i) fun t => eq (carry 0 a d i t j q) v
    let t := carry 0 (app d i) m (app f i) (Induction.action 0 a d f i j q) x (snd l)
    let p := chain 0 b u y v (snd r) (chain 0 b y z v (back 0 b z y w) t)
    app (six s a h d j g f) p

def meetingType := meetingArgs all fun _ _ _ _ _ _ _ _ _ l r => eq (fst r) (fst l)

theorem meetingChecked : Every .empty (meeting 0) (arr identifyType meetingType 0) :=
  validate (by unfold accepts; decide +kernel)

def meetingOp := Expr.two .app (meeting 0) identifyOp
theorem meetingReady : Every .empty meetingOp (meetingType 0) :=
  meetingChecked.app identifyReady

end RSTT.FlatParameters.Derivation.Relative
