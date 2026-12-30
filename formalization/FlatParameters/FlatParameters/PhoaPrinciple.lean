import FlatParameters.PhoaBounds

/-!
# The endpoint form of Phoa's principle implies the zero-cut horn rule

Only two consequences of endpoint evaluation into the two-simplex
are needed. The endpoints are ordered and evaluation is injective.
The inverse polynomial is constructed from the given lattice operations.
-/
namespace RSTT.FlatParameters.Derivation.GluingHorn.Phoa
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 28000
set_option maxHeartbeats 5600000

def ordered (a b e m : Form) := all (arr a a) fun f => ord m (app f b) (app f e)
def detected (a b e : Form) := all (arr a a) fun f => all (arr a a) fun g =>
  arr (eq (app f b) (app g b)) (arr (eq (app f e) (app g e)) (eq f g))
def principle (a b e m : Form) := Form.prod (ordered a b e m) (detected a b e)
def phoa := principle I lo hi meet

def start (a b m n : Form) :=
  all a fun x => all a fun y => eq x (interpolate m n x y b)
def finish (a e m n : Form) :=
  all a fun x => all a fun y => arr (ord m x y) (eq y (interpolate m n x y e))

def startTerm := lam (U 0) fun a => lam a fun b => lam (op a) fun m => lam (op a) fun n =>
  lam (lowerBound a b m) fun l => lam (symmetric a m) fun c =>
  lam (aboveJoin a m n) fun u => lam a fun x => lam a fun y =>
    let p := chain 0 a (two m y b) (two m b y) b (two c y b) (app l y)
    let v := back 0 a (two n x b) x (three u x b (app l x))
    carry 0 a (lam a fun z => eq x (two n x z)) b v (two m y b) (back 0 a (two m y b) b p)
def startType := all (U 0) fun a => all a fun b => all (op a) fun m => all (op a) fun n =>
  arr (lowerBound a b m) (arr (symmetric a m) (arr (aboveJoin a m n) (start a b m n)))

def finishTerm := lam (U 0) fun a => lam a fun e => lam (op a) fun m => lam (op a) fun n =>
  lam (upperBound a e m) fun l => lam (symmetric a n) fun c =>
  lam (aboveJoin a m n) fun u => lam a fun x => lam a fun y => lam (ord m x y) fun h =>
    let p := chain 0 a (two n x y) (two n y x) y (two c x y) (three u y x h)
    let v := back 0 a (two n x y) y p
    carry 0 a (lam a fun z => eq y (two n x z)) y v (two m y e) (back 0 a (two m y e) y (app l y))
def finishType := all (U 0) fun a => all a fun e => all (op a) fun m => all (op a) fun n =>
  arr (upperBound a e m) (arr (symmetric a n) (arr (aboveJoin a m n) (finish a e m n)))

def toNormalTerm := lam (U 0) fun a => lam a fun b => lam a fun e =>
  lam (op a) fun m => lam (op a) fun n =>
  lam (start a b m n) fun s => lam (finish a e m n) fun t =>
  lam (principle a b e m) fun p => lam (arr a a) fun f => lam a fun i =>
    let x := app f b
    let y := app f e
    let g := lam a (interpolate m n x y)
    let u := four (snd p) f g (two s x y) (three t x y (app (fst p) f))
    ap (lam (arr a a) fun h => app h i) u
def toNormalType := all (U 0) fun a => all a fun b => all a fun e =>
  all (op a) fun m => all (op a) fun n =>
  arr (start a b m n) (arr (finish a e m n)
    (arr (principle a b e m) (normalAt a b e m n)))

theorem startChecked : Every .empty (startTerm 0) (startType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem finishChecked : Every .empty (finishTerm 0) (finishType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem toNormalChecked : Every .empty (toNormalTerm 0) (toNormalType 0) :=
  validate (by unfold accepts; decide +kernel)

def first := Expr.two .app (evaluate (evaluate (evaluate (startTerm 0) (I 0) (lo 0))
  (meet 0) (join 0)) (.basic .botLe) (.basic .meetComm)) joined
def last := Expr.two .app (evaluate (evaluate (evaluate (finishTerm 0) (I 0) (hi 0))
  (meet 0) (join 0)) (.basic .leTop) (.basic .joinComm)) joined

theorem firstTyped (Γ : Env) : Judges Γ first (start I lo meet join 0) := by
  have h : Judges Γ (startTerm 0) (startType 0) := startChecked.closed 0 Γ
  have s := (((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app (.basic .join)
  exact ((s.app (.basic .botLe)).app (.basic .meetComm)).app (joinedTyped Γ)

theorem lastTyped (Γ : Env) : Judges Γ last (finish I hi meet join 0) := by
  have h : Judges Γ (finishTerm 0) (finishType 0) := finishChecked.closed 0 Γ
  have s := (((h.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app (.basic .join)
  exact ((s.app (.basic .leTop)).app (.basic .joinComm)).app (joinedTyped Γ)

def toNormal := Expr.two .app (evaluate (evaluate (evaluate (toNormalTerm 0)
  (I 0) (lo 0)) (hi 0) (meet 0)) (join 0) first) last

theorem toNormalTyped (Γ : Env) : Judges Γ toNormal (arr phoa normal 0) := by
  have h : Judges Γ (toNormalTerm 0) (toNormalType 0) := toNormalChecked.closed 0 Γ
  have s := (((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  exact ((s.app (.basic .join)).app (firstTyped Γ)).app (lastTyped Γ)

def ofPhoa (v : Expr) := ofNormal (.two .app toNormal v)

theorem unaryOfPhoa {Γ : Env} {v : Expr} (hv : Judges Γ v (phoa 0)) :
    Judges Γ (ofPhoa v) (GluingHorn.unary 0) :=
  unaryOfNormal ((toNormalTyped Γ).app hv)

theorem innerCutOfPhoa {Γ : Env} {v : Expr} (hv : Judges Γ v (phoa 0)) :
    Judges Γ (cutSquare (ofPhoa v)) (innerCut 0) :=
  cutSquareTyped (unaryOfPhoa hv)

theorem phoaTyped (Γ : Env) : Judges Γ (phoa 0) (.univ 0) :=
  closed (TT.checked 100 (by decide +kernel)) Γ

def impliesUnary := Expr.bind .lam (phoa 0) (ofPhoa (.var 0))
def impliesCut := Expr.bind .lam (phoa 0) (cutSquare (ofPhoa (.var 0)))

theorem impliesUnaryTyped (Γ : Env) :
    Judges Γ impliesUnary (arr phoa GluingHorn.unary 0) :=
  .lam (phoaTyped Γ) (unaryOfPhoa (.var (Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩)))

theorem impliesCutTyped (Γ : Env) :
    Judges Γ impliesCut (arr phoa innerCut 0) :=
  .lam (phoaTyped Γ) (innerCutOfPhoa (.var (Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩)))

end RSTT.FlatParameters.Derivation.GluingHorn.Phoa
