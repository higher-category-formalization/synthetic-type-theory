import FlatParameters.PromotionFixed

/-! Pass from the two endpoint computations to the path of triangles. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def rowsAt (a m d i : Form) := all a fun j => arr (ord m j i) (two d i j)
def triangleExt := lam GluingHorn.fe fun fe =>
  lam (U 0) fun a => lam (op a) fun m => lam (domain a) fun d =>
  lam (pathSystem a m d) fun f => lam (pathSystem a m d) fun g =>
  lam (equalOn a m f g) fun p =>
    let atRows := lam a fun i =>
      let columns := lam a fun j => five fe (ord m j i) (constLine (ord m j i) (two d i j))
        (two f i j) (two g i j) (two p i j)
      let u := lam a fun j => arr (ord m j i) (two d i j)
      five fe a u (app f i) (app g i) columns
    five fe a (lam a (rowsAt a m d)) f g atRows

def triangleExtType := all (U 0) fun a => all (op a) fun m => all (domain a) fun d =>
  all (pathSystem a m d) fun f => all (pathSystem a m d) fun g =>
    arr (equalOn a m f g) (eq f g)

theorem triangleExtChecked : Every .empty (triangleExt 0) (arr GluingHorn.fe triangleExtType 0) :=
  validate (by unfold accepts; decide +kernel)

def extOp := Expr.two .app (triangleExt 0) extProof.read
theorem extReady : Every .empty extOp (triangleExtType 0) :=
  triangleExtChecked.app GluingHorn.feTyped

def compare := lam triangleExtType fun ext =>
  lam (U 0) fun a => lam a fun b => lam a fun e => lam (op a) fun m => lam (domain a) fun d =>
    let t := pathSystem a m d
    lam (arr a t) fun k => lam t fun f => lam t fun g =>
    lam (equalOn a m (app k b) f) fun l =>
    lam (equalOn a m (app k e) g) fun r => lam (eq (app k b) (app k e)) fun p =>
      let x := app k b
      let y := app k e
      let u := back 0 t x f (six ext a m d x f l)
      let v := six ext a m d y g r
      chain 0 t f x g u (chain 0 t x y g p v)

def compareSpec := all (U 0) fun a => all a fun b => all a fun e =>
  all (op a) fun m => all (domain a) fun d =>
    let t := pathSystem a m d
    all (arr a t) fun k => all t fun f => all t fun g =>
    arr (equalOn a m (app k b) f)
      (arr (equalOn a m (app k e) g) (arr (eq (app k b) (app k e)) (eq f g)))

theorem compareCase : Every .empty (compare 0) (arr triangleExtType compareSpec 0) :=
  validate (by unfold accepts; decide +kernel)
def compareOp := Expr.two .app (compare 0) extOp
theorem compareReady : Every .empty compareOp (compareSpec 0) := compareCase.app extReady

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
