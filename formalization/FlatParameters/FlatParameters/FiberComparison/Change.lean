import FlatParameters.FiberComparison.Compose

/-! Changing either endpoint of a path by induction on a specified
path gives an equivalence. -/
namespace RSTT.FlatParameters.Equiv
open TT
variable {Γ : Env} {a x y z p : Expr} {i : Nat}

def changeType (x y z : Expr) := equivType (.two .ident y z) (.two .ident x z)
def changeStart (i : Nat) (a x y z p : Expr) :=
  pathRec i a x (changeType (shift2 x) (.var 1) (shift2 z))
    (identity i (.two .ident x z)) y p

theorem feedChange (x y z p : Expr) :
    sub (feed y p) (changeType (shift2 x) (.var 1) (shift2 z)) = changeType x y z := by
  simp only [changeType, sub_equivType, sub, feed1, feed2]

theorem changeTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hz : Judges Γ z a) :
    Judges Γ (changeType x y z) (.univ i) := by
  simpa only [changeType, Nat.max_self] using equivTyped (Judges.ident ha hy hz) (Judges.ident ha hx hz)

theorem changeStartTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hz : Judges Γ z a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (changeStart i a x y z p) (equivType (.two .ident y z) (.two .ident x z)) := by
  have m := changeTyped (alongLift ha a x) (alongLift hx a x) (alongPoint Γ a x) (alongLift hz a x)
  change Judges Γ _ (changeType x y z)
  rw [← feedChange x y z p]
  refine pathRecTyped ha hx m ?_ hy hp
  rw [feedChange]
  exact identityTyped (.ident ha hx hz)

def finishType (x y z : Expr) := equivType (.two .ident x y) (.two .ident x z)
def changeEnd (i : Nat) (a x y z p : Expr) :=
  pathRec i a y (finishType (shift2 x) (shift2 y) (.var 1))
    (identity i (.two .ident x y)) z p

theorem feedFinish (x y z p : Expr) :
    sub (feed z p) (finishType (shift2 x) (shift2 y) (.var 1)) = finishType x y z := by
  simp only [finishType, sub_equivType, sub, feed1, feed2]

theorem finishTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hz : Judges Γ z a) :
    Judges Γ (finishType x y z) (.univ i) := by
  simpa only [finishType, Nat.max_self] using equivTyped (Judges.ident ha hx hy) (Judges.ident ha hx hz)

theorem changeEndTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hz : Judges Γ z a) (hp : Judges Γ p (.two .ident y z)) :
    Judges Γ (changeEnd i a x y z p) (equivType (.two .ident x y) (.two .ident x z)) := by
  have m := finishTyped (alongLift ha a y) (alongLift hx a y) (alongLift hy a y) (alongPoint Γ a y)
  change Judges Γ _ (finishType x y z)
  rw [← feedFinish x y z p]
  refine pathRecTyped ha hy m ?_ hz hp
  rw [feedFinish]
  exact identityTyped (.ident ha hx hy)

end RSTT.FlatParameters.Equiv
