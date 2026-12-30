import FlatParameters.TriangleCriterion
import FlatParameters.FlatCategories

/-! The dependent inner-horn test on every triangle, including the
decoder of the actual classifier. -/
namespace RSTT.FlatParameters.Triangle
open TT
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {Γ : Env} {x h v : Expr}

def innerOn (d : Form) :=
  let a := Form.all TT.simplex (Form.app d)
  let b := Form.all TT.horn fun t => Form.app d (Form.fst t)
  Form.isEquiv a b (Form.lam a fun f => Form.lam TT.horn fun z => Form.app f (Form.fst z))

def hornTest := Form.lam (Form.arr TT.simplex (Form.U 0)) innerOn 0

theorem hornTestTyped (Γ : Env) : Judges Γ hornTest testType :=
  closed (TT.checked 86 rfl) Γ

def squareInput (x h u : Expr) :=
  Expr.two .app Categories.square (.two .app (powMap x.power (powMap x h)) u)
def triangleInput (h u : Expr) := Expr.two .app hornTest (restricted h u)

theorem coordinates :
    Conv (squareInput (.var 2) (.var 1) (.var 0)) (triangleInput (.var 1) (.var 0)) :=
  ((Derivation.conversion _ _ 55).get (by decide +kernel)).down

theorem atCoordinates (x h u : Expr) : Conv (squareInput x h u) (triangleInput h u) := by
  let s := Test.args x h u
  have t := coordinates.subst s
  simp only [squareInput,triangleInput,sub,sub_powMap,Expr.power,sub_fn,sub_restricted,
    constSub s (Categories.squareTyped .empty),constSub s (hornTestTyped .empty)] at t
  exact t

theorem inputComparison (x h : Expr) :
    Conv (Categories.inner x h) (fromSquares x h hornTest) := by
  apply Conv.bind (.refl _)
  simp only [Display.sectionBody, Display.eval, Transpose.act, wk_powMap, wk_power,
    Expr.closed_wk _ 0 (Categories.squareTyped .empty).scope,
    Expr.closed_wk _ 0 (hornTestTyped .empty).scope]
  exact atCoordinates _ _ _

def inner (x h : Expr) := allTriangles x h hornTest
def promote (x h v : Expr) := Expr.two .app (extend x h hornTest) v

theorem fromSquaresTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U)) :
    Judges Γ (fromSquares x h hornTest) (.univ 1) := by
  let w := x.power.power
  have z := Judges.here (Γ:=Γ) (a:=w)
  let D := Γ.bind w
  have g := (hh.wkFn w).wkFn shape
  have t := topShape D
  unfold w at z
  simp only [wk_power] at z
  have u := z.wkFn shape
  have k := u.applyFn ((rowTyped _).applyFn t)
  rw [wk_power] at k
  have d := k.applyFn ((columnTyped _).applyFn t)
  have m := g.applyFn d
  have q := (hornTestTyped D).applyFn (.lam (shapeTyped _) m)
  exact .pi hx.power.power q

theorem promoteTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
    (hv : Judges Γ v (Categories.inner x h)) : Judges Γ (promote x h v) (inner x h) :=
  (extendTyped hx hh (hornTestTyped Γ)).applyFn
    (hv.conv (fromSquaresTyped hx hh) (inputComparison _ _))

def universal := promote TT.cat TT.objects (.one .fst (.one .snd (.one .snd Categories.decodeConditions)))

theorem universalTyped (Γ : Env) : Judges Γ universal (inner TT.cat TT.objects) :=
  promoteTyped (Categories.categoryTyped Γ) (Categories.objectsTyped Γ) (Categories.decoderInner Γ)

end RSTT.FlatParameters.Triangle
