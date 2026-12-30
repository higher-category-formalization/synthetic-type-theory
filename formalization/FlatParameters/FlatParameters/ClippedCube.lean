import FlatParameters.ClippedPack

/-! The cube map is curried. The next input is clipped by the
current bound, then passed as the new bound to the remaining map.
The action on curried cubes prepends the clipped head. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}


def bound (u : Expr) := minAt (.var 0) (u.wk 0)

def clipUnder : Nat → Expr → Expr
| 0, _ => .one .refl (.basic .lo)
| n+1, u => .bind .lam eye (.two .app
    (act n (sectionType n (bound u)) (push n (u.wk 0) (.var 0)))
    (clipUnder n (bound u)))

def clip (n : Nat) := clipUnder n (.basic .hi)

theorem sub_clipUnder (s : Sub) (n : Nat) (u : Expr) :
    sub s (clipUnder n u) = clipUnder n (sub s u) := by
  induction n generalizing s u with
  | zero => rfl
  | succ n ih =>
    simp only [clipUnder,sub,sub_act,sub_sectionType,sub_push,sub_wk,ih,bound,minAt,evaluate]
    rfl

theorem clipUnderTyped (n : Nat) (hu : Judges Γ u eye) :
    Judges Γ (clipUnder n u) (cubes n (sectionType n u)) := by
  induction n generalizing Γ u with
  | zero => exact .refl (.basic .lo)
  | succ n ih =>
    have hx : Judges (Γ.bind eye) (.var 0) eye := .here
    have h := hu.wk eye
    have a := minTyped hx h
    have t := (actTyped n (sectionTyped n a) (pushTyped n h hx)).applyFn (ih a)
    rw [Detection.Assembly.cubes_succ,Expr.power,Expr.fn,
      Detection.Assembly.wk_cubes,wk_sectionType]
    exact .lam (.basic .interval) t

theorem clipTyped (Γ : Env) (n : Nat) : Judges Γ (clip n) (cubes n (shape n)) :=
  clipUnderTyped n (.basic .hi)

theorem beta (n : Nat) (u x : Expr) :
    Conv (.two .app (clipUnder (n+1) u) x)
      (.two .app (act n (sectionType n (minAt x u)) (push n u x)) (clipUnder n (minAt x u))) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub,sub_act,sub_sectionType,sub_push,sub_clipUnder,
    sub_replace (u.wk 0),Expr.sub_wk]
  unfold bound minAt evaluate
  simp only [sub,sub_replace (u.wk 0),Expr.sub_wk]
  exact .refl _

theorem onCons (u x : Expr) (p : List Expr) :
    Conv (value (x :: p) (clipUnder (p.length+1) u))
      (prepend p.length u x (value p (clipUnder p.length (minAt x u)))) :=
  (valuesCongr p (beta p.length u x)).trans
    ((actValue p _ _ _).trans (pushBeta _ _ _ _))

theorem get_congr (i : Nat) (e : Conv x y) : Conv (get i x) (get i y) := by
  induction i generalizing x y with
  | zero => exact .one e
  | succ i ih => exact ih (.one (.one e))

theorem readHead (u x : Expr) (p : List Expr) :
    Conv (get 0 (value (x :: p) (clipUnder (p.length+1) u))) (minAt x u) :=
  (get_congr 0 (onCons u x p)).trans .fst

theorem readTail (u x : Expr) (p : List Expr) (i : Nat) :
    Conv (get (i+1) (value (x :: p) (clipUnder (p.length+1) u)))
      (get i (value p (clipUnder p.length (minAt x u)))) :=
  (get_congr (i+1) (onCons u x p)).trans
    (get_congr i ((Conv.one Conv.snd).trans .fst))

end RSTT.FlatParameters.Probes.Clipped
