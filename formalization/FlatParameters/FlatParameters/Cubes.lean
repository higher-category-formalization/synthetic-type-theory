import FlatParameters.IntervalSections

/-! Curried n-cubes. A zero-cube is an element, and the first
application of the adjunction supplies an extra interval variable. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ : Env} {x y p h : Expr} {i j k : Nat}

def cubes : Nat → Expr → Expr
| 0, y => y
| n+1, y => cubes n y.power

def act : Nat → Expr → Expr → Expr
| 0, _, h => h
| n+1, x, h => act n x.power (powMap x h)

def iterated : Nat → Expr → Expr → Expr
| 0, _, p => p
| n+1, y, p => predicate y (iterated n y.power p)

theorem sub_cubes (s : Sub) (n : Nat) (y : Expr) :
    sub s (cubes n y) = cubes n (sub s y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp only [cubes,ih,Expr.power,sub_fn,sub]

theorem sub_act (s : Sub) (n : Nat) (x h : Expr) :
    sub s (act n x h) = act n (sub s x) (sub s h) := by
  induction n generalizing x h with
  | zero => rfl
  | succ n ih => simp only [act,ih,Expr.power,sub_fn,sub,sub_powMap]

theorem sub_iterated (s : Sub) (n : Nat) (y p : Expr) :
    sub s (iterated n y p) = iterated n (sub s y) (sub s p) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp only [iterated,ih,sub_predicate,Expr.power,sub_fn,sub]

theorem cubesTyped (n : Nat) (hy : Judges Γ y (.univ i)) :
    Judges Γ (cubes n y) (.univ i) := by
  induction n generalizing y with
  | zero => exact hy
  | succ n ih => exact ih hy.power

theorem actTyped (n : Nat) (hx : Judges Γ x (.univ i)) (hh : Judges Γ h (x.fn y)) :
    Judges Γ (act n x h) ((cubes n x).fn (cubes n y)) := by
  induction n generalizing x y h with
  | zero => exact hh
  | succ n ih => exact ih hx.power (powerAction hx hh)

theorem iteratedTyped (n : Nat) (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p ((cubes n y).fn (.univ i))) :
    Judges Γ (iterated n y p) (y.fn (.univ i)) := by
  induction n generalizing Γ y with
  | zero => exact hp.fromLock
  | succ n ih => exact predicateTyped hy (ih hy.power.again hp.again)

def tested (n : Nat) (x p h : Expr) :=
  Display.sections (cubes n x) p (act n x h)

theorem testedTyped (n : Nat) (hx : Judges Γ x (.univ k))
    (hp : Judges Γ p ((cubes n y).fn (.univ j))) (hh : Judges Γ h (x.fn y)) :
    Judges Γ (tested n x p h) (.univ (max k j)) :=
  Display.sectionsTyped (cubesTyped n hx) hp (actTyped n hx hh)

theorem powered_eq (x p h : Expr) :
    Conv (Display.powered x p h) (Display.sections x.power p (powMap x h)) := by
  apply Conv.bind (.refl _)
  apply Conv.two (.refl _)
  rw [Display.eval,wk_powMap]
  exact (powBeta _ _ _).symm

end RSTT.FlatParameters.Transpose
