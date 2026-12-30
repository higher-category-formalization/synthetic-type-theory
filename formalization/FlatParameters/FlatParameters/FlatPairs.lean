import FlatParameters.ConstantFibers
import FlatParameters.Embeddings

/-! Flat commutes with binary products. Only one factor is eliminated,
by comparing both projections over that factor. -/
namespace RSTT.FlatParameters.Products
open TT LICS.Mode
variable {Γ : Env} {a b y : Expr} {i : Nat}

def sliceFlat (i : Nat) (a b y : Expr) :=
  let u := FlatFiber.right (pairOf a b) (firstOf a b) y
  let v := Expr.one .flat (slice a b y)
  let z := Expr.one .flat b
  let w := slice (.one .flat a) z (.one .introFlat y)
  let l := FlatEquiv.map i i b (slice a b y) (enter i a b y)
  Equiv.compose i i u v w
    (FlatFiber.asInverse i i (pairOf a b) a (firstOf a b) y)
    (Equiv.compose i i v z w (Equiv.symm i i z v l)
      (enter i (.one .flat a) z (.one .introFlat y)))

def splitFlat (i : Nat) (a b : Expr) :=
  Descent.apply i (.one .flat (pairOf a b)) (pairOf (.one .flat a) (.one .flat b))
    (.one .flat a) (.one .mapFlat (firstOf a b)) (firstOf (.one .flat a) (.one .flat b))
    (FlatPi.lam a (sliceFlat i (a.wk 0) (b.wk 0) (.var 0)))

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ i))
include ha hb

theorem sliceFlatTyped (hy : Judges (Γ.lock flat) y a) :
    Judges Γ (sliceFlat i a b y) (equivType (FlatFiber.right (pairOf a b) (firstOf a b) y)
      (slice (.one .flat a) (.one .flat b) (.one .introFlat y))) := by
  have v := sliceTyped ha hb hy
  have w := sliceTyped (.flat ha) (.flat hb) (.introFlat hy)
  have l := FlatEquiv.mapTyped hb v (enterTyped ha hb hy)
  have s := Equiv.symmTyped (.flat hb) (.flat v) l
  have u := FlatFiber.rightTyped (sameTyped ha hb) ha (firstOfTyped ha hb) hy
  have e := FlatFiber.asInverseTyped (sameTyped ha hb) ha (firstOfTyped ha hb) hy
  rw [Nat.max_self] at u
  exact Equiv.composeTyped u (.flat v) w e
    (Equiv.composeTyped (.flat v) (.flat hb) w s (enterTyped (.flat ha) (.flat hb) (.introFlat hy)))

theorem splitFlatTyped :
    Judges Γ (splitFlat i a b)
      (equivType (.one .flat (pairOf a b)) (pairOf (.one .flat a) (.one .flat b))) := by
  have u := Judges.flat (sameTyped ha hb)
  have v := sameTyped (.flat ha) (.flat hb)
  have f := Judges.mapFlat (firstOfTyped ha hb)
  have g := firstOfTyped (.flat ha) (.flat hb)
  refine Descent.applyTyped u v (.flat ha) f g ?_
  let w := Expr.one .flat a
  let B := pairOf (.one .flat a) (.one .flat b)
  let G := firstOf (.one .flat a) (.one .flat b)
  let F := Expr.one .mapFlat (firstOf a b)
  let A := Expr.one .flat (pairOf a b)
  apply Descent.onPoints (b:=Descent.point (A.wk 0) (B.wk 0) (F.wk 0) (G.wk 0) (.var 0))
    (j:=i) ha
  · have d := equivTyped (fiberTyped (u.wk w) ((Judges.flat ha).wk w) (f.wkFn w) .here)
      (fiberTyped (v.wk w) ((Judges.flat ha).wk w) (g.wkFn w) .here)
    simp only [Nat.max_self] at d
    exact d
  · have d (z : Expr) : sub boxTop (z.wk 0) = z.wk 0 := branch_wk z
    rw [branch, Descent.sub_point,d,d,d,d]
    simp only [A,B,F,G,wk_pairOf,wk_firstOf, Expr.wk]
    exact sliceFlatTyped (ha.wkLock a flat) (hb.wkLock a flat) (Judges.top (bottom _))

end
end RSTT.FlatParameters.Products
