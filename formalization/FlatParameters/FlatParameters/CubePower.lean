import FlatParameters.CubeSquare

/-! One step of cube induction. A flat line supplies flat endpoints.
After extending endpoint lifts we can apply the construction again to
the power map, using the square lemma. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode
variable {Γ : Env} {a b f h p x : Expr} {i j : Nat}

def points (a b f : Expr) := FlatPi.pi b (fiber (a.wk 0) (f.wk 0) (.var 0))
def fill (h p g : Expr) := atLine h g
  (FlatPi.app p (.two .app g lo)) (FlatPi.app p (.two .app g hi))
def powerPoints (b h p : Expr) :=
  FlatPi.lam b.power (fill (h.wk 0) (p.wk 0) (.var 0))

theorem sub_points (s : Sub) (a b f : Expr) :
    sub s (points a b f) = points (sub s a) (sub s b) (sub s f) := by
  simp only [points,FlatPi.sub_pi,sub_fiber,sub_wk,sub]; rfl

theorem wk_points (a b f : Expr) :
    (points a b f).wk 0 = points (a.wk 0) (b.wk 0) (f.wk 0) := by
  simp only [wk_subst,sub_points]

theorem wk_full (a b f : Expr) :
    (full a b f).wk 0 = full (a.wk 0) (b.wk 0) (f.wk 0) := by
  simp only [wk_subst,sub_full]

theorem wk_embedding (a b f : Expr) :
    (embedding a b f).wk 0 = embedding (a.wk 0) (b.wk 0) (f.wk 0) := by
  simp only [wk_subst,sub_embedding]

theorem addFlat (h : Judges Γ p a) (w : Expr) :
    Judges (Γ.snoc flat w) (p.wk 0) (a.wk 0) := by
  rw [← rename_succ,← rename_succ]; exact h.ren RenOK.weak

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b))
include ha hb hf

theorem fiberAtTop :
    Judges (Γ.snoc flat b) (fiber (a.wk 0) (f.wk 0) (.var 0)) (.univ (max i j)) :=
  (fiberTyped (ha.wkLock b flat) (hb.wkLock b flat)
    (hf.lockFn b flat) (Judges.top (bottom _))).fromLock

theorem pointsTyped : Judges Γ (points a b f) (.univ (max i j)) := by
  have t := FlatPi.piTyped hb (fiberAtTop ha hb hf)
  rw [Nat.max_eq_right (Nat.le_max_right i j)] at t
  exact t

theorem pointAt (hp : Judges Γ p (points a b f)) (hx : Judges (Γ.lock flat) x b) :
    Judges Γ (FlatPi.app p x) (fiber a f x) := by
  have k := FlatPi.appTyped (fiberAtTop ha hb hf) hp hx
  rw [← sub_replace,sub_fiber,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at k
  exact k

theorem fillTyped (hh : Judges Γ h (full a b f)) (hp : Judges Γ p (points a b f))
    (hx : Judges (Γ.lock flat) x b.power) :
    Judges Γ (fill h p x) (powerFiber a f x) :=
  run hh hx.fromLock
    (pointAt ha hb hf hp (hx.applyFn (.basic .lo)))
    (pointAt ha hb hf hp (hx.applyFn (.basic .hi)))

theorem powerPointsTyped (hh : Judges Γ h (full a b f)) (hp : Judges Γ p (points a b f)) :
    Judges Γ (powerPoints b h p) (points a.power b.power (powMap a f)) := by
  let w := b.power
  have g : Judges ((Γ.snoc flat b.power).lock flat) (.var 0) (b.power.wk 0) :=
    Judges.top (bottom _)
  rw [wk_power] at g
  have u := addFlat hh w
  have v := addFlat hp w
  rw [wk_full] at u
  rw [wk_points] at v
  refine FlatPi.lamTyped hb.power (fiberAtTop ha.power hb.power (powerAction ha hf)) ?_
  rw [wk_power,wk_powMap]
  exact fillTyped (ha.wkLock w flat) (hb.wkLock w flat) (hf.lockFn w flat) u v g

end
end RSTT.FlatParameters.Detection
