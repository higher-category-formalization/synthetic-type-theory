import FlatParameters.FlatFiberPair

/-! Eliminate the modal first projection with a dependent motive.
The second component is an ordinary path throughout the branch. -/
namespace RSTT.FlatParameters.FlatFiber
open TT LICS.Mode
variable {Γ : Env} {a b f x y z p : Expr} {i j : Nat}

def rightType (j : Nat) (a b f y z p : Expr) :=
  roundTrip (forward a f y) (back j a b f y) (.pack (right a f y) z p)

def rightMotive (j : Nat) (a b f y z : Expr) :=
  Expr.bind .pi (eqAt f y z)
    (rightType j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (z.wk 0) (.var 0))

def rightCase (i j : Nat) (a b f y z : Expr) :=
  Expr.bind .letFlat z
    (.bind .lam (eqAt (f.wk 0) (y.wk 0) (.one .introFlat (.var 0)))
      (rightBoxPath i j ((a.wk 0).wk 0) ((b.wk 0).wk 0) ((f.wk 0).wk 0) ((y.wk 0).wk 0)
        (.var 1) (.var 0)))

def rightPathAt (i j : Nat) (a b f y z : Expr) :=
  let w := right a f y
  let m := repack w z
  let p := Expr.two .app (rightCase i j a b f y (.one .fst z)) (.one .snd z)
  let q := repackPath (.one .flat a) (fiberBody (.one .mapFlat f) (.one .introFlat y)) z
  concat (max i j) w (twice (forward a f y) (back j a b f y) z) m z p q

theorem sub_rightType (s : Sub) (j : Nat) (a b f y z p : Expr) :
    sub s (rightType j a b f y z p) =
      rightType j (sub s a) (sub s b) (sub s f) (sub s y) (sub s z) (sub s p) := by
  simp only [rightType, roundTrip, twice, sub, sub_forward, sub_back, sub_right]

theorem sub_rightMotive (s : Sub) (j : Nat) (a b f y z : Expr) :
    sub s (rightMotive j a b f y z) =
      rightMotive j (sub s a) (sub s b) (sub s f) (sub s y) (sub s z) := by
  simp only [rightMotive, eqAt, sub, sub_rightType, sub_wk]; rfl

theorem backRepack (j : Nat) (a b f y z : Expr) :
    Conv (.two .app (back j a b f y) (repack (right a f y) z))
      (.two .app (back j a b f y) z) := by
  apply Conv.trans (backBeta _ _ _ _ _ _)
  exact Conv.trans (.two (.bind .fst (.refl _)) .snd) (backBeta _ _ _ _ _ _).symm

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hy : Judges (Γ.lock flat) y b)
include ha hb hf hy

theorem rightMotiveTyped (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (rightMotive j a b f y z) (.univ (max j (max i j))) := by
  let d := eqAt f y z
  have v := pairFiber (.flat (ha.wkLock d)) (.flat (hb.wkLock d)) (.mapFlat (hf.lockFn d))
    (.introFlat (hy.wkLock d)) (hz.wk d) (Judges.here (a:=d))
  exact .pi (eqTyped hb hf hy hz)
    (roundTripTyped (rightTyped (ha.wkLock d) (hb.wkLock d) (hf.lockFn d) (hy.wkLock d))
      (forwardTyped (ha.wkLock d) (hb.wkLock d) (hf.lockFn d) (hy.wkLock d))
      (backTyped (ha.wkLock d) (hb.wkLock d) (hf.lockFn d) (hy.wkLock d)) v)

theorem rightCaseTyped (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (rightCase i j a b f y z) (rightMotive j a b f y z) := by
  let w := Expr.one .flat a
  have m := rightMotiveTyped (ha.wkLock w) (hb.wkLock w)
    (hf.lockFn w) (hy.wkLock w) (Judges.here (a:=w))
  let d := eqAt (f.wk 0) (y.wk 0) (.one .introFlat (.var 0))
  have v : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) := Judges.top (bottom _)
  have e := eqTyped (hb.wkLock a flat) (hf.lockFn a flat) (hy.wkLock a flat) (.introFlat v)
  have p := rightBoxPathTyped ((ha.wkLock a flat).wkLock d) ((hb.wkLock a flat).wkLock d)
    ((hf.lockFn a flat).lockFn d) ((hy.wkLock a flat).wkLock d) (v.wkLock d) (Judges.here (a:=d))
  have t := Judges.lam e p
  have q : branch (rightMotive j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (.var 0)) =
      rightMotive j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (.one .introFlat (.var 0)) := by
    have k (u : Expr) : sub boxTop (u.wk 0) = u.wk 0 := branch_wk u
    simp only [branch, sub_rightMotive, k]; rfl
  have r := Judges.letFlat (LICS.Mode.refl plain) ha m (by rw [q]; exact t) hz
  rw [← sub_replace, sub_rightMotive] at r
  simp only [sub_replace, Expr.sub_wk] at r
  exact r

theorem rightAtPair (hz : Judges Γ z (.one .flat a)) (hp : Judges Γ p (eqAt f y z)) :
    Judges Γ (.two .app (rightCase i j a b f y z) p) (rightType j a b f y z p) := by
  have t := (rightCaseTyped ha hb hf hy hz).app hp
  rw [← sub_replace, sub_rightType] at t
  simp only [sub_replace, Expr.sub_wk] at t
  exact t

theorem rightPathAtTyped (hz : Judges Γ z (right a f y)) :
    Judges Γ (rightPathAt i j a b f y z) (roundTrip (forward a f y) (back j a b f y) z) := by
  have m := rightTyped ha hb hf hy
  have k := rightAtPair ha hb hf hy (.fst hz) (pathOfFiber hz)
  have r := repackPathTyped (.flat ha) (fiberBodyTyped (.flat ha) (.flat hb)
    (.mapFlat hf) (.introFlat hy)) hz
  have u := (forwardTyped ha hb hf hy).applyFn ((backTyped ha hb hf hy).applyFn hz)
  have v := repackTyped m hz
  have l := k.conv (.ident m u v) (.two (.two (.refl _) (backRepack _ _ _ _ _ _)) (.refl _))
  exact Judges.concat m u v hz l r

end
end RSTT.FlatParameters.FlatFiber
