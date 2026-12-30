import FlatParameters.RhoReflect

/-! Contract the fiber at a boundary whose first edge is locally cocartesian, allowing its eta expansion. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Faces
def first (i b v d : Form) := Geometry.edge i (Triangular.base i b v d)
def last (i r d : Form) := Geometry.edge i (Triangular.across i r d)
def init (i b v d c : Form) := lam (first i b v d) fun f => app (fst c) (app f b)
def endAt (i b r d : Form) := Geometry.eval i (Triangular.across i r d) b
def rim (i b v r d c : Form) :=
  edges (first i b v d) (last i r d) (init i b v d c) (endAt i b r d)
def res (i b m v r d c : Form) :=
  lam (Triangular.sections i m d) fun z =>
    record (first i b v d) (last i r d) (init i b v d c) (endAt i b r d)
      (Geometry.side i b v z) (Geometry.diag i r z) (app (snd c) (two z b b))

def visible (i b m v r d q c : Form) :=
  let t := Triangular.sections i m d
  let k := res i b m v r d c
  all (rim i b v r d c) fun z =>
    arr (app q (lam i (app (fst z)))) (contr (Form.fiber t k z))

def arguments (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  Triangular.data bind fun i b m v r h d =>
  bind (Triangular.labels i b v d) fun q => bind (Triangular.corner b m v r d) (k i b m v r h d q)
def prove := lam pointLaw fun take =>
  arguments lam fun i b m v r _ d q c =>
  lam (Triangular.fixed i b m v r d q c) fun witness =>
    let a := three d b b (app r b)
    let s := first i b v d
    let f := six take a s (last i r d) (init i b v d c) (endAt i b r d) (Triangular.sections i m d)
    let k := three f (res i b m v r d c) q witness
    lam (rim i b v r d c) fun z => lam (app q (lam i (app (fst z)))) fun u =>
      let t := fst z
      two k z (carry 0 s q (lam i (app t)) u t (unary .eta t))
def claim := arguments all fun i b m v r _ d q c =>
  arr (Triangular.fixed i b m v r d q c) (visible i b m v r d q c)

theorem proveChecked : Every .empty (prove 0) (arr pointLaw claim 0) :=
  validate (by unfold accepts; decide +kernel)

def proof := Expr.two .app (prove 0) pointOp
theorem ready : Every .empty proof (claim 0) :=
  proveChecked.app projected

end Faces
end RSTT.FlatParameters.Derivation.Promotion.Rho
