import FlatParameters.UnaryAssemble
import FlatParameters.UnaryProjection

/-! Coordinates in the cube test are ordinary interval variables.
Only the map from the cube is flat. -/

namespace RSTT.FlatParameters.Detection.Assembly
open TT Transpose
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000
variable {Γ : Env} {b p q u : Expr}

def coordinates : Nat → Env → Env
| 0, Γ => Γ
| n+1, Γ => coordinates n (Γ.bind I)

def under : Nat → Expr → Expr
| 0, t => t
| n+1, t => under n (t.wk 0)

def evaluateAt : Nat → Expr → Expr
| 0, q => q
| n+1, q => evaluateAt n (Display.eval q)

theorem cubes_succ (n : Nat) (x : Expr) : cubes (n+1) x = (cubes n x).power := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih x.power

theorem act_succ (n : Nat) (x f : Expr) :
    act (n+1) x f = powMap (cubes n x) (act n x f) := by
  induction n generalizing x f with
  | zero => rfl
  | succ n ih => exact ih x.power (powMap x f)

theorem wk_cubes (n : Nat) (x : Expr) : (cubes n x).wk 0 = cubes n (x.wk 0) := by
  rw [wk_subst,sub_cubes,← wk_subst]

theorem wk_act (n : Nat) (x f : Expr) :
    (act n x f).wk 0 = act n (x.wk 0) (f.wk 0) := by
  rw [wk_subst,sub_act,← wk_subst,← wk_subst]

theorem next (n : Nat) (hq : Judges Γ q (cubes (n+1) b)) :
    Judges (Γ.bind I) (Display.eval q) (cubes n (b.wk 0)) := by
  rw [cubes_succ] at hq
  rw [← wk_cubes]
  exact (hq.wkFn I).applyFn Judges.here

def assemble : Nat → Expr → Expr → Expr → Expr → Expr
| 0, b, p, q, u => Display.embed b p q u
| n+1, b, p, q, u =>
  let a := Display.total b p
  let f := Display.fst b p
  join (cubes n a) (cubes n b) (act n a f) q
    (assemble n (b.wk 0) (p.wk 0) (Display.eval q) u)

def lifting (n : Nat) (b p q : Expr) :=
  let a := Display.total b p
  fiber (cubes n a) (act n a (Display.fst b p)) q

theorem atCube (n : Nat) (hp : Judges Γ p (b.fn (.univ 0)))
    (hq : Judges Γ q (cubes n b)) :
    Judges (coordinates n Γ) (.two .app (under n p) (evaluateAt n q)) (.univ 0) := by
  induction n generalizing Γ b p q with
  | zero => exact hp.applyFn hq
  | succ n ih => exact ih (hp.wkFn I) (next n hq)

theorem assembleTyped (n : Nat) (hb : Judges Γ b (.univ 1))
    (hp : Judges Γ p (b.fn (.univ 0))) (hq : Judges Γ q (cubes n b))
    (hu : Judges (coordinates n Γ) u (.two .app (under n p) (evaluateAt n q))) :
    Judges Γ (assemble n b p q u) (lifting n b p q) := by
  induction n generalizing Γ b p q with
  | zero => exact Display.embedTyped hb hp hq hu
  | succ n ih =>
    have k := ih (hb.wk I) (hp.wkFn I) (next n hq) hu
    have ha : Judges Γ (Display.total b p) (.univ 1) := Display.totalTyped hb hp
    unfold lifting at k ⊢
    simp only [cubes_succ,act_succ] at hq ⊢
    refine joinTyped (cubesTyped n ha) (cubesTyped n hb)
      (actTyped n ha (Display.fstTyped hb hp)) hq ?_
    rw [wk_cubes,wk_act,Display.wk_fst,Display.wk_total]
    exact k

end RSTT.FlatParameters.Detection.Assembly

namespace RSTT.FlatParameters.Derivation.GluingHorn.Unary
open TT Detection.Assembly LICS.Mode
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

def context (Γ : Env) (n : Nat) := coordinates n (fresh Γ n)
def testPoint (n : Nat) := Expr.two .app (under n (law.wk 0)) (evaluateAt n (.var 0))
def onCubes (Γ : Env) := ∀ n, ∃ u, Judges (context Γ n) u (testPoint n)

theorem cubeTyped (Γ : Env) (n : Nat) :
    Judges (fresh Γ n) (.var 0) (Transpose.cubes n (base.wk 0)) := by
  rw [← wk_cubes]
  exact (Judges.top (LICS.Mode.bottom _)).fromLock

theorem testPointTyped (Γ : Env) (n : Nat) :
    Judges (context Γ n) (testPoint n) (.univ 0) :=
  atCube n ((lawTyped _).lockFn _ flat).fromLock (cubeTyped Γ n)

theorem fromCubes {Γ : Env} (h : onCubes Γ) : covers Γ := by
  intro n
  obtain ⟨u,hu⟩ := h n
  have k := Detection.Assembly.assembleTyped n ((baseTyped _).wkLock _ flat).fromLock
    ((lawTyped _).lockFn _ flat).fromLock (cubeTyped Γ n) hu
  unfold lift Detection.face total π₁
  rw [wk_cubes,wk_act,Display.wk_total,Display.wk_fst]
  exact ⟨_, k⟩

end RSTT.FlatParameters.Derivation.GluingHorn.Unary
