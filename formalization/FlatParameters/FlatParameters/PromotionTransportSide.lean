import FlatParameters.PromotionRowCancel

/-! The transported bottom row and the constant copy of the side have the same diagonal. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def source (a b m d : Form) := all a fun i => all a fun j => arr (ord m j i) (app (bottom a b d) i)
def uniqueness (a b m v r d q : Form) :=
  let t := source a b m d
  all t fun x => all t fun y => arr (app q (Geometry.side a b v x))
    (arr (app q (Geometry.side a b v y))
    (arr (eq (Geometry.diag a r x) (Geometry.diag a r y)) (eq x y)))
def initialLine (a b v n x : Form) :=
  lam a fun i => five n b i b (app v i) x
def accepted (a b v d q n : Form) :=
  all (two d b b) fun x => app q (initialLine a b v n x)
def agreeDiag := lam GluingHorn.fe fun ext => setting lam fun a b _ m r v _ d n s z =>
  let x := acrossBottom a b m v n z
  let y := flatRow a b m v z
  five ext a (bottom a b d) (Geometry.diag a r x) (Geometry.diag a r y)
    (lam a fun i => three s b i (three z i b (app v i)))
def agreeType := setting all fun a b _ m r v _ _ n _ z =>
  eq (Geometry.diag a r (acrossBottom a b m v n z)) (Geometry.diag a r (flatRow a b m v z))

theorem agreeChecked : Every .empty (agreeDiag 0) (arr GluingHorn.fe agreeType 0) :=
  validate (by unfold accepts; decide +kernel)

def rowArgs (a b m v r d n z : Form) :=
  all (arr (Extension.sideType a b d) (U 0)) fun q =>
    arr (uniqueness a b m v r d q) (arr (accepted a b v d q n)
      (arr (app q (Geometry.side a b v z)) (agreesBelow a b m v n z)))
def transportSide := lam agreeType fun agree => setting lam fun a b e m r v w d n s z =>
  lam (arr (Extension.sideType a b d) (U 0)) fun q =>
  lam (uniqueness a b m v r d q) fun cancel =>
  lam (accepted a b v d q n) fun l =>
  lam (app q (Geometry.side a b v z)) fun h =>
    let p := five (six agree a b e m r v) w d n s z
    five cancel (acrossBottom a b m v n z) (flatRow a b m v z) (app l (three z b b (app v b))) h p
def transportType := setting all fun a b _ m r v _ d n _ z => rowArgs a b m v r d n z

theorem transportChecked : Every .empty (transportSide 0) (arr agreeType transportType 0) :=
  validate (by unfold accepts; decide +kernel)
def transportOp := Expr.two .app (transportSide 0) (.two .app (agreeDiag 0) extProof.read)
theorem transportReady : Every .empty transportOp (transportType 0) :=
  transportChecked.app (agreeChecked.app GluingHorn.feTyped)

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
