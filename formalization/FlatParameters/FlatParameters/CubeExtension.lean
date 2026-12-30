import FlatParameters.CubeFamily

/-! An ordinary section of P along every line whose endpoints lie in
P gives the required line extension property of the projection. -/
namespace RSTT.FlatParameters.Detection
open TT
variable {Γ : Env} {b p g h u v : Expr} {i j : Nat}

def span (p g : Expr) :=
  (Expr.two .app p (.two .app g lo)).fn
    ((Expr.two .app p (.two .app g hi)).fn (Display.sections I p g))
def closed (b p : Expr) := Expr.bind .pi b.power (span (p.wk 0) (.var 0))
def projectLift (b p h g u v : Expr) :=
  let x := Display.get 0 b p (.two .app g lo) u
  let y := Display.get 0 b p (.two .app g hi) v
  let s := Display.includeAt I b p g (atLine h g x y)
  assemble (Display.total b p) b (Display.fst b p) g s
def liftAt (b p h g : Expr) :=
  let d := Display.over b p (.two .app g lo)
  let r := Display.over b p (.two .app g hi)
  Expr.bind .lam d (.bind .lam (r.wk 0)
    (projectLift (shift2 b) (shift2 p) (shift2 h) (shift2 g) (.var 1) (.var 0)))
def projectionFull (b p h : Expr) :=
  Expr.bind .lam b.power (liftAt (b.wk 0) (p.wk 0) (h.wk 0) (.var 0))

theorem sub_span (s : Sub) (p g : Expr) :
    sub s (span p g) = span (sub s p) (sub s g) := by
  simp only [span,sub_fn,Display.sub_sections,sub,I,lo,hi]

theorem sub_closed (s : Sub) (b p : Expr) :
    sub s (closed b p) = closed (sub s b) (sub s p) := by
  simp only [closed,sub_span,Expr.power,sub_fn,sub,sub_wk]; rfl

theorem wk_closed (b p : Expr) : (closed b p).wk 0 = closed (b.wk 0) (p.wk 0) := by
  simp only [wk_subst,sub_closed]

theorem wkClosed (hh : Judges Γ h (closed b p)) (w : Expr) :
    Judges (Γ.bind w) (h.wk 0) (closed (b.wk 0) (p.wk 0)) := by
  rw [← wk_closed]; exact hh.wk w

theorem spanTyped (hp : Judges Γ p (b.fn (.univ j))) (hg : Judges Γ g b.power) :
    Judges Γ (span p g) (.univ j) := by
  have k := (hp.applyFn (hg.applyFn (.basic .lo))).fn
    ((hp.applyFn (hg.applyFn (.basic .hi))).fn (Display.sectionsTyped (.basic .interval) hp hg))
  simp only [Nat.zero_max,Nat.max_self] at k
  exact k

theorem closedTyped (hb : Judges Γ b (.univ i)) (hp : Judges Γ p (b.fn (.univ j))) :
    Judges Γ (closed b p) (.univ (max i j)) := by
  have k := Judges.here (Γ:=Γ) (a:=b.power)
  rw [wk_power] at k
  exact .pi hb.power (spanTyped (hp.wkFn b.power) k)

theorem runClosed (hh : Judges Γ h (closed b p)) (hg : Judges Γ g b.power)
    (hu : Judges Γ u (.two .app p (.two .app g lo)))
    (hv : Judges Γ v (.two .app p (.two .app g hi))) :
    Judges Γ (atLine h g u v) (Display.sections I p g) := by
  have t := hh.app hg
  rw [← sub_replace,sub_span,sub_replace,Expr.sub_wk] at t
  exact (t.applyFn hu).applyFn hv

section
variable (hb : Judges Γ b (.univ 0)) (hp : Judges Γ p (b.fn (.univ 0)))
    (hh : Judges Γ h (closed b p))
include hb hp hh

theorem projectLiftTyped (hg : Judges Γ g b.power)
    (hu : Judges Γ u (Display.over b p (.two .app g lo)))
    (hv : Judges Γ v (Display.over b p (.two .app g hi))) :
    Judges Γ (projectLift b p h g u v)
      (powerFiber (Display.total b p) (Display.fst b p) g) := by
  have x := Display.getTyped hb hp (hg.applyFn (.basic .lo)) hu
  have y := Display.getTyped hb hp (hg.applyFn (.basic .hi)) hv
  have s := Display.includeTyped (.basic .interval) hb hp hg (runClosed hh hg x y)
  rw [← Display.indexed_eq] at s
  exact assembleTyped (Display.totalTyped hb hp) hb (Display.fstTyped hb hp) hg s

theorem liftAtTyped (hg : Judges Γ g b.power) :
    Judges Γ (liftAt b p h g) (boundary (Display.total b p) (Display.fst b p) g) := by
  let s := Display.over b p (.two .app g lo)
  let z := (Display.over b p (.two .app g hi)).wk 0
  have u := (Judges.here (Γ:=Γ) (a:=Display.over b p (.two .app g lo))).wk z
  have v : Judges ((Γ.bind s).bind z) (.var 0) (shift2 (Display.over b p (.two .app g hi))) := .here
  simp only [shift2,Display.wk_over] at u v
  have k := projectLiftTyped ((hb.wk s).wk z) ((hp.wkFn s).wkFn z)
    (wkClosed (wkClosed hh s) z) (wkPower (wkPower hg s) z) u v
  have l := Display.overTyped hb hp (hg.applyFn (.basic .lo))
  have r := Display.overTyped hb hp (hg.applyFn (.basic .hi))
  rw [boundary,Expr.fn,wk_fn,Expr.fn,wk_powerFiber,wk_powerFiber,Display.wk_total,
    Display.wk_total,Display.wk_fst,Display.wk_fst]
  exact .lam l (.lam (r.wk s) k)

theorem projectionFullTyped :
    Judges Γ (projectionFull b p h) (full (Display.total b p) b (Display.fst b p)) := by
  let w := b.power
  have k := Judges.here (Γ:=Γ) (a:=b.power)
  rw [wk_power] at k
  rw [full,Display.wk_total,Display.wk_fst]
  exact .lam hb.power (liftAtTyped (hb.wk w) (hp.wkFn w) (wkClosed hh w) k)

end
end RSTT.FlatParameters.Detection
