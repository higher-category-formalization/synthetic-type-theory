import FlatParameters.CubeSlices

/-! Extend from endpoint lines across a square by taking slices,
using the original extension, then assembling in the other order. -/
namespace RSTT.FlatParameters.Detection
open TT
variable {Γ : Env} {a b f g h u v i j : Expr}

def row (g j : Expr) := Expr.bind .lam I (evaluate (g.wk 0) (.var 0) (j.wk 0))
def column (a b f g h u v j : Expr) :=
  atLine h (row g j) (slice a b f (.two .app g lo) u j) (slice a b f (.two .app g hi) v j)
def cell (a b f g h u v i j : Expr) :=
  slice a b f (row g j) (column a b f g h u v j) i
def liftRow (a b f g h u v i : Expr) :=
  assemble a b f (.two .app g i) (.bind .lam I
    (cell (a.wk 0) (b.wk 0) (f.wk 0) (g.wk 0) (h.wk 0) (u.wk 0) (v.wk 0) (i.wk 0) (.var 0)))
def square (a b f g h u v : Expr) :=
  assemble a.power b.power (powMap a f) g (.bind .lam I
    (liftRow (a.wk 0) (b.wk 0) (f.wk 0) (g.wk 0) (h.wk 0) (u.wk 0) (v.wk 0) (.var 0)))
def squareAt (a b f g h : Expr) :=
  let s := endAt a.power (powMap a f) g lo
  let t := endAt a.power (powMap a f) g hi
  Expr.bind .lam s (.bind .lam (t.wk 0)
    (square (shift2 a) (shift2 b) (shift2 f) (shift2 g) (shift2 h) (.var 1) (.var 0)))
def fullPower (a b f h : Expr) := Expr.bind .lam b.power.power
  (squareAt (a.wk 0) (b.wk 0) (f.wk 0) (.var 0) (h.wk 0))

theorem rowBeta (g i j : Expr) :
    Conv (.two .app (row g j) i) (evaluate g i j) := by
  apply Conv.trans .beta
  simp only [evaluate,Expr.subst,Expr.sub_wk]; exact .refl _

theorem wkPower (hg : Judges Γ g b.power) (w : Expr) :
    Judges (Γ.bind w) (g.wk 0) (b.wk 0).power := hg.wkFn w

theorem wkSquare (hg : Judges Γ g b.power.power) (w : Expr) :
    Judges (Γ.bind w) (g.wk 0) (b.wk 0).power.power := by
  have k := wkPower hg w
  rw [wk_power] at k
  exact k

theorem wkLift (hu : Judges Γ u (powerFiber a f g)) (w : Expr) :
    Judges (Γ.bind w) (u.wk 0) (powerFiber (a.wk 0) (f.wk 0) (g.wk 0)) := by
  rw [← wk_powerFiber]; exact hu.wk w

theorem rowTyped (hg : Judges Γ g b.power.power) (hj : Judges Γ j I) :
    Judges Γ (row g j) b.power :=
  .lam (.basic .interval) (((wkSquare hg I).applyFn .here).applyFn (hj.wk I))

section
variable (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0)) (hf : Judges Γ f (a.fn b))
    (hg : Judges Γ g b.power.power) (hh : Judges Γ h (full a b f))
    (hu : Judges Γ u (powerFiber a f (.two .app g lo)))
    (hv : Judges Γ v (powerFiber a f (.two .app g hi)))
include ha hb hf hg hh hu hv

theorem columnTyped (hj : Judges Γ j I) :
    Judges Γ (column a b f g h u v j) (powerFiber a f (row g j)) := by
  have r := rowTyped hg hj
  have p := sliceTyped ha hb hf (hg.applyFn (.basic .lo)) hu hj
  have q := sliceTyped ha hb hf (hg.applyFn (.basic .hi)) hv hj
  exact run hh r
    (p.conv (endTyped ha hb hf r (.basic .lo)) (Transpose.fiberPoint (rowBeta _ _ _).symm))
    (q.conv (endTyped ha hb hf r (.basic .hi)) (Transpose.fiberPoint (rowBeta _ _ _).symm))

theorem cellTyped (hi' : Judges Γ i I) (hj : Judges Γ j I) :
    Judges Γ (cell a b f g h u v i j) (endAt a f (.two .app g i) j) :=
  (sliceTyped ha hb hf (rowTyped hg hj) (columnTyped ha hb hf hg hh hu hv hj) hi').conv
    (endTyped ha hb hf (hg.applyFn hi') hj) (Transpose.fiberPoint (rowBeta _ _ _))

theorem liftRowTyped (hi' : Judges Γ i I) :
    Judges Γ (liftRow a b f g h u v i) (powerFiber a f (.two .app g i)) :=
  assembleTyped ha hb hf (hg.applyFn hi') (.lam (.basic .interval)
    (cellTyped (ha.wk I) (hb.wk I) (hf.wkFn I) (wkSquare hg I) (wkFull hh I)
      (wkLift hu I) (wkLift hv I) (hi'.wk I) .here))

theorem squareTyped :
    Judges Γ (square a b f g h u v) (powerFiber a.power (powMap a f) g) := by
  have k := liftRowTyped (ha.wk I) (hb.wk I) (hf.wkFn I) (wkSquare hg I)
    (wkFull hh I) (wkLift hu I) (wkLift hv I) (Judges.here (a:=I))
  rw [powerFiber,← wk_power,← wk_powMap] at k
  exact assembleTyped ha.power hb.power (powerAction ha hf) hg (.lam (.basic .interval) k)

omit hu hv in
theorem squareAtTyped : Judges Γ (squareAt a b f g h) (boundary a.power (powMap a f) g) := by
  let s := powerFiber a f (.two .app g lo)
  let t := powerFiber a f (.two .app g hi)
  let w := t.wk 0
  have p := (Judges.here (Γ:=Γ) (a:=powerFiber a f (.two .app g lo))).wk w
  have q : Judges ((Γ.bind s).bind w) (.var 0)
      (shift2 (powerFiber a f (.two .app g hi))) := .here
  simp only [shift2,wk_powerFiber] at p q
  have k := squareTyped ((ha.wk s).wk w) ((hb.wk s).wk w) ((hf.wkFn s).wkFn w)
    (wkSquare (wkSquare hg s) w) (wkFull (wkFull hh s) w) p q
  have l := powerFiberTyped ha hb hf (hg.applyFn (.basic .lo))
  have r := powerFiberTyped ha hb hf (hg.applyFn (.basic .hi))
  rw [boundary,Expr.fn,wk_fn,Expr.fn,wk_powerFiber,wk_powerFiber,wk_power,wk_power,wk_powMap,wk_powMap]
  exact .lam l (.lam (r.wk s) k)

omit hg hu hv in
theorem fullPowerTyped : Judges Γ (fullPower a b f h) (full a.power b.power (powMap a f)) := by
  let w := b.power.power
  have g := Judges.here (Γ:=Γ) (a:=b.power.power)
  rw [wk_power,wk_power] at g
  rw [full,wk_power,wk_powMap]
  exact .lam hb.power.power (squareAtTyped (ha.wk w) (hb.wk w) (hf.wkFn w) g (wkFull hh w))

end
end RSTT.FlatParameters.Detection
