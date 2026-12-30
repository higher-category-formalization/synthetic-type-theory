import FlatParameters.FiberComparison.DomainMaps

/-! Projecting after transport gives the original point. The
path component is an argument in the induction motive. -/
namespace RSTT.FlatParameters.Domain
open TT
variable {Γ : Env} {b c d h x u p q : Expr} {k l : Nat}

def endType (l : Nat) (c h d u x q p : Expr) :=
  let w := fiber c h d
  Expr.two .ident (.pack w u (.two .app (shift l c h d u x q) p)) (.pack w x p)

def endMotive (l : Nat) (c h d u x q : Expr) :=
  Expr.bind .pi (point h d x)
    (endType l (c.wk 0) (h.wk 0) (d.wk 0) (u.wk 0) (x.wk 0) (q.wk 0) (.var 0))

def endBody (l : Nat) (c h d u : Expr) :=
  endMotive l (shift2 c) (shift2 h) (shift2 d) (shift2 u) (.var 1) (.var 0)

def finish (k l : Nat) (c h d u x q p : Expr) :=
  let t := Expr.bind .lam (point h d u)
    (.one .refl (.pack ((fiber c h d).wk 0) (u.wk 0) (.var 0)))
  Expr.two .app (pathRec (max k l) c u (endBody l c h d u) t x q) p

theorem sub_endType (s : Sub) (l : Nat) (c h d u x q p : Expr) :
    sub s (endType l c h d u x q p) =
      endType l (sub s c) (sub s h) (sub s d) (sub s u) (sub s x) (sub s q) (sub s p) := by
  simp only [endType, sub_fiber, sub, sub_shift]

theorem sub_endMotive (s : Sub) (l : Nat) (c h d u x q : Expr) :
    sub s (endMotive l c h d u x q) =
      endMotive l (sub s c) (sub s h) (sub s d) (sub s u) (sub s x) (sub s q) := by
  simp only [endMotive, point, sub_endType, sub, sub_wk]; rfl

theorem feedEnd (l : Nat) (c h d u x q : Expr) :
    sub (feed x q) (endBody l c h d u) = endMotive l c h d u x q := by
  simp only [endBody, sub_endMotive, sub, feed0, feed1, feed2]

section
variable (hc : Judges Γ c (.univ k)) (hb : Judges Γ b (.univ l))
    (hh : Judges Γ h (c.fn b)) (hd : Judges Γ d b) (hu : Judges Γ u c)
include hc hb hh hd hu

theorem endTypeTyped (hx : Judges Γ x c) (hq : Judges Γ q (.two .ident u x))
    (hp : Judges Γ p (point h d x)) : Judges Γ (endType l c h d u x q p) (.univ (max k l)) :=
  .ident (fiberTyped hc hb hh hd)
    (pairFiber hc hb hh hd hu ((shiftTyped hc hb hh hd hu hx hq).applyFn hp))
    (pairFiber hc hb hh hd hx hp)

theorem endMotiveTyped (hx : Judges Γ x c) (hq : Judges Γ q (.two .ident u x)) :
    Judges Γ (endMotive l c h d u x q) (.univ (max k l)) := by
  let w := point h d x
  have m := Judges.pi (.ident hb (hh.applyFn hx) hd)
    (endTypeTyped (hc.wk w) (hb.wk w) (hh.wkFn w) (hd.wk w)
      (hu.wk w) (hx.wk w) (hq.wk w) (Judges.here (a:=w)))
  rw [Nat.max_eq_right (Nat.le_max_right k l)] at m
  exact m

theorem finishTyped (hx : Judges Γ x c) (hq : Judges Γ q (.two .ident u x))
    (hp : Judges Γ p (point h d x)) : Judges Γ (finish k l c h d u x q p) (endType l c h d u x q p) := by
  have m := endMotiveTyped (alongLift hc c u) (alongLift hb c u) (alongFn hh c u)
    (alongLift hd c u) (alongLift hu c u) (alongPoint Γ c u) (alongPath Γ c u)
  let w := point h d u
  have v := pairFiber (hc.wk w) (hb.wk w) (hh.wkFn w) (hd.wk w)
    (hu.wk w) (Judges.here (a:=w))
  have n := endTypeTyped (hc.wk w) (hb.wk w) (hh.wkFn w) (hd.wk w)
    (hu.wk w) (hu.wk w) (.refl (hu.wk w)) (Judges.here (a:=w))
  have e := (Judges.refl v).conv n
    (.two (.pack (.refl _) (.refl _) (shiftRefl _ _ _ _ _ _).symm) (.refl _))
  have r := Judges.lam (.ident hb (hh.applyFn hu) hd) e
  have t := pathRecTyped (b:=endBody l c h d u) hc hu m (by rw [feedEnd]; exact r) hx hq
  rw [feedEnd] at t
  have s := t.app hp
  rw [← sub_replace, sub_endType] at s
  simp only [sub_replace, Expr.sub_wk] at s
  unfold finish
  rw [wk_fiber]
  exact s

end
end RSTT.FlatParameters.Domain
