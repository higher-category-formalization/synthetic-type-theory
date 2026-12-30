import FlatParameters.ComparisonBranch
import FlatParameters.ClippedRaw

/-! The descending n-simplex with a variable upper bound.
Its last comparison at each step is stored after the tail.
This lets us read coordinates without eliminating proofs. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}


def tailType (n : Nat) (u x : Expr) :=
  Expr.bind .sigma (sectionType n x) ((below x u).wk 0)

theorem sub_sectionType (s : Sub) (n : Nat) (u : Expr) :
    sub s (sectionType n u) = sectionType n (sub s u) := by
  induction n generalizing s u with
  | zero => rfl
  | succ n ih =>
    simp only [sectionType,sub,sub_wk,evaluate,ih]
    rfl

theorem sub_tailType (s : Sub) (n : Nat) (u x : Expr) :
    sub s (tailType n u x) = tailType n (sub s u) (sub s x) := by
  simp only [tailType,sub,sub_wk,sub_below,sub_sectionType]

theorem wk_sectionType (n : Nat) (u : Expr) :
    (sectionType n u).wk 0 = sectionType n (u.wk 0) := by
  rw [wk_subst,sub_sectionType,wk_subst]

theorem at_head (n : Nat) (u x : Expr) :
    Expr.subst 0 x (tailType n (u.wk 0) (.var 0)) = tailType n u x := by
  rw [← sub_replace,sub_tailType,sub_replace (u.wk 0),Expr.sub_wk]
  rfl

theorem sectionTyped (n : Nat) (hu : Judges Γ u eye) :
    Judges Γ (sectionType n u) (.univ 0) := by
  induction n generalizing Γ u with
  | zero => exact .ident (.basic .interval) (.basic .lo) (.basic .lo)
  | succ n ih =>
    exact .sigma (.basic .interval) (.sigma (ih .here)
      ((belowTyped (Judges.here (a:=eye)) (hu.wk eye)).wk _))

theorem shapeTyped (Γ : Env) (n : Nat) : Judges Γ (shape n) (.univ 0) :=
  sectionTyped n (.basic .hi)

def next (z : Expr) := Expr.one .fst (.one .snd z)

def get : Nat → Expr → Expr
| 0, z => .one .fst z
| i+1, z => get i (next z)

theorem sub_get (s : Sub) (i : Nat) (z : Expr) :
    sub s (get i z) = get i (sub s z) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih => rw [get,ih]; rfl

theorem tailTyped (hz : Judges Γ z (sectionType (n+1) u)) :
    Judges Γ (next z) (sectionType n (.one .fst z)) := by
  have h : Judges Γ (.one .snd z)
      (Expr.subst 0 (.one .fst z) (tailType n (u.wk 0) (.var 0))) := .snd hz
  rw [at_head] at h
  exact .fst h

theorem getTyped (hz : Judges Γ z (sectionType n u)) {i : Nat} (hi : i < n) :
    Judges Γ (get i z) eye := by
  induction n generalizing i z u with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    cases i with
    | zero => exact .fst hz
    | succ i => exact ih (tailTyped hz) (Nat.lt_of_succ_lt_succ hi)

def proj (n : Nat) (i : Fin n) := Expr.bind .lam (shape n) (get i.val (.var 0))

theorem projTyped (Γ : Env) (n : Nat) (i : Fin n) :
    Judges Γ (proj n i) ((shape n).fn eye) := by
  have h := Judges.here (Γ:=Γ) (a:=sectionType n (.basic .hi))
  rw [wk_sectionType] at h
  exact .lam (shapeTyped Γ n) (getTyped h i.isLt)

theorem projBeta (n : Nat) (i : Fin n) (z : Expr) :
    Conv (.two .app (proj n i) z) (get i.val z) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_get]
  exact .refl _

end RSTT.FlatParameters.Probes.Clipped
