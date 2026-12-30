import FlatParameters.FixedRestriction
import FlatParameters.PromotionReduction

namespace RSTT.FlatParameters.Derivation.Promotion.FixedHorn
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def tagAt (b y : Form) := lam b fun z => eq (fst z) y
def source (b t r y : Form) := Form.sum t fun z => app (tagAt b y) (app r z)
def target (b y : Form) := Form.sum b (app (tagAt b y))
def rho (b t r y : Form) := lam (source b t r y) fun z =>
  pair (target b y) (app r (fst z)) (snd z)
def fixed (b t r y : Form) := isEquiv (source b t r y) (target b y) (rho b t r y)
def test (s g k l t r q : Form) :=
  all s fun y => arr (app q y) (fixed (edges s g k l) t r y)
def cocartAt (i b m v r h d f : Form) :=
  let w := edges (sideType i b d) (diagonalType i d) (sideAt i b d) (diagonalAt i b d)
  fixed w (pathSystem i m d) (Geometry.restrict i b m v r h d) f
def onEvery (i b m v r h d q : Form) :=
  all (sideType i b d) fun f => arr (app q f) (cocartAt i b m v r h d f)
def convertWith (op : Form → Form → Form) :=
  all (U 0) fun a => all (U 0) fun s => all (U 0) fun g =>
  all (arr s a) fun k => all (arr g a) fun l => all (U 0) fun t =>
  all (arr t (edges s g k l)) fun r => all (arr s (U 0)) fun q =>
    op (conclusion s g k l t r q) (test s g k l t r q)
def applyData (op : Form → Form → Form) :=
  lam (convertWith op) fun z =>
  system lam fun i b m v r h d => lam (arr (sideType i b d) (U 0)) fun q =>
    let e := four z (two d b b) (sideType i b d) (diagonalType i d) (sideAt i b d)
    four e (diagonalAt i b d) (pathSystem i m d) (Geometry.restrict i b m v r h d) q
def interval (op : Form → Form → Form) (i b m v r h : Form) :=
  all (domain i) fun d => all (arr (sideType i b d) (U 0)) fun q =>
    op (universal i b m v r h d q) (onEvery i b m v r h d q)
def res (op : Form → Form → Form) := system all fun i b m v r h d =>
  all (arr (sideType i b d) (U 0)) fun q =>
    op (universal i b m v r h d q) (onEvery i b m v r h d q)
def forward := applyData arr
def backward := applyData (fun x y => arr y x)
def forwardType := arr (convertWith arr) (res arr)
def backwardType := arr (convertWith (fun x y => arr y x)) (res (fun x y => arr y x))
theorem there : Every .empty FixedSide.toFixed.read (convertWith arr 0) := FixedSide.toFixedTyped
theorem here : Every .empty FixedSide.fromFixed.read (convertWith (fun x y => arr y x) 0) :=
  FixedSide.fromFixedTyped
theorem forwardChecked : Every .empty (forward 0) (forwardType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem backwardChecked : Every .empty (backward 0) (backwardType 0) :=
  validate (by unfold accepts; decide +kernel)



def forth := onTriangles (.two .app (forward 0) FixedSide.toFixed.read)
def back := onTriangles (.two .app (backward 0) FixedSide.fromFixed.read)
theorem forthTyped (Γ : Env) : Judges Γ forth (interval arr I lo meet low same uniq 0) := by
  have e := (forwardChecked.app there).closed 0 Γ
  exact (((((e.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)
theorem backTyped (Γ : Env) :
    Judges Γ back (interval (fun x y => arr y x) I lo meet low same uniq 0) := by
  have e := (backwardChecked.app here).closed 0 Γ
  exact (((((e.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

def D := free 0
def allFixed (d : Form) := onEvery I lo meet low same uniq d (Q d)
def lifted (f : Expr) := Expr.bind .lam Input.d (evaluate f (D 1) (Q D 1))
theorem qTyped (Γ : Env) : Judges (Γ.bind Input.d) (Q D 1) (arr (sideType I lo D) (U 0) 1) :=
  ofOld (g:=[Input.d]) (TT.checked 135 (by decide +kernel)) (Extends.empty.bind _)
theorem fixedTyped (Γ : Env) :
    Judges Γ (lifted forth) (all (domain I) (fun d => arr (allLocal d) (allFixed d)) 0) :=
  .lam (Input.dTyped Γ) (((forthTyped (Γ.bind Input.d)).app .here).app (qTyped Γ))
theorem fibersTyped (Γ : Env) :
    Judges Γ (lifted back) (all (domain I) (fun d => arr (allFixed d) (allLocal d)) 0) :=
  .lam (Input.dTyped Γ) (((backTyped (Γ.bind Input.d)).app .here).app (qTyped Γ))

end RSTT.FlatParameters.Derivation.Promotion.FixedHorn
