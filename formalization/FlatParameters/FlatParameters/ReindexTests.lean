import FlatParameters.SegalComparison
import FlatParameters.FiberSegal

/-! The two pointwise tests needed on the line. The Segal test
is inferred from innerness on constant triangles. -/
namespace RSTT.FlatParameters.Realization
open TT Derivation
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
variable {Γ : Env} {x a h u p r v : Expr}

def U := Expr.univ 0
def I := Expr.basic .interval
def segalCode := Expr.bind .lam U (TT.segal (Form.free 0) 1)
theorem codeTyped (Γ : Env) : Judges Γ segalCode (U.fn U) := closed (TT.checked 95 rfl) Γ

theorem beta (a : Expr) : Conv (.two .app segalCode a) (Horn.segalType a) := by
  apply Conv.trans .beta
  change Conv (Expr.subst 0 a (Horn.segalType (.var 0))) _
  rw [← sub_replace,Horn.sub_segalType]
  exact .refl _

def inferAt (x v : Expr) := Expr.bind .lam x (Triangle.atConstant (v.wk 0) (.var 0))

theorem wkInner (hv : Judges Γ v (Triangle.inner x h)) (a : Expr) :
    Judges (Γ.bind a) (v.wk 0) (Triangle.inner (x.wk 0) (h.wk 0)) := by
  have k := hv.wk a
  simp only [Triangle.inner,wk_subst,Triangle.sub_allTriangles,
    constSub _ (Triangle.hornTestTyped .empty)] at k ⊢
  exact k

theorem inferTyped {level : Nat} (hx : Judges Γ x (.univ level)) (hh : Judges Γ h (x.fn U))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (inferAt x v) (Display.sections x segalCode h) := by
  have k := Triangle.fiberSegal (hh.wkFn x) (wkInner hv x) (Judges.here (a:=x))
  exact .lam hx (k.conv (Display.sectionBodyTyped (codeTyped _) hh) (beta _).symm)

def onLine (r u : Expr) := Expr.bind .lam I (.two .app (r.wk 0) (Display.eval u))
def lineFamily (x h u : Expr) := Expr.two .app (powMap x h) u

theorem onLineTyped {level : Nat} (hx : Judges Γ x (.univ level)) (hh : Judges Γ h (x.fn U))
    (hp : Judges Γ p (U.fn U)) (hr : Judges Γ r (Display.sections x p h))
    (hu : Judges Γ u x.power) :
    Judges Γ (onLine r u) (Display.sections I p (lineFamily x h u)) := by
  have q := (powerAction hx hh).applyFn hu
  have k := Display.sectionAt (Display.sectionWk hr I) ((hu.wkFn I).applyFn .here)
  refine .lam (.basic .interval) (k.conv (Display.sectionBodyTyped hp q) (.two (.refl _) ?_))
  exact ((Conv.two (convWk (powBeta x h u)) (.refl (.var 0))).trans
    (by rw [wk_after]; exact afterBeta _ _ _ _)).symm

end RSTT.FlatParameters.Realization
